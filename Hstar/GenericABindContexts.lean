module

public import Hstar.GenericABind

/-! Contextual comparison in the extended head machine. Contexts can put
a hole in either application field and can close its lambda or pair names. -/

@[expose] public section

namespace Hstar.GenericABind

/-- The first unused name, including when reasoning inside a live world. -/
def Expr.nameBound {n : Nat} : Expr n → Nat
  | .var _ | .code _ => 0
  | .atom (.rigid a) | .atom (.retract a) | .atom (.sec a) => a + 1
  | .app f x | .join f x => max f.nameBound x.nameBound
  | .lam b | .bind b => b.nameBound

def Observes (t : Expr 0) : Prop := Converges t.nameBound t

inductive Context (n : Nat) : Nat → Type where
  | hole : Context n n
  | appLeft {m} (c : Context n m) (x : Expr m) : Context n m
  | appRight {m} (f : Expr m) (c : Context n m) : Context n m
  | joinLeft {m} (c : Context n m) (x : Expr m) : Context n m
  | joinRight {m} (f : Expr m) (c : Context n m) : Context n m
  | lam {m} (c : Context n (m + 1)) : Context n m
  | bind {m} (c : Context n (m + 2)) : Context n m

namespace Context

def fill {n m : Nat} (c : Context n m) (x : Expr n) : Expr m :=
  match c with
  | .hole => x
  | .appLeft c a => .app (c.fill x) a
  | .appRight f c => .app f (c.fill x)
  | .joinLeft c a => .join (c.fill x) a
  | .joinRight f c => .join f (c.fill x)
  | .lam c => .lam (c.fill x)
  | .bind c => .bind (c.fill x)

def comp {n m k : Nat} (outer : Context m k) (inner : Context n m) : Context n k :=
  match outer with
  | .hole => inner
  | .appLeft c a => .appLeft (c.comp inner) a
  | .appRight f c => .appRight f (c.comp inner)
  | .joinLeft c a => .joinLeft (c.comp inner) a
  | .joinRight f c => .joinRight f (c.comp inner)
  | .lam c => .lam (c.comp inner)
  | .bind c => .bind (c.comp inner)

@[simp] theorem fill_comp {n m k : Nat} (outer : Context m k) (inner : Context n m)
    (x : Expr n) : (outer.comp inner).fill x = outer.fill (inner.fill x) := by
  induction outer <;> simp [comp, fill, *]

end Context

def Less {n : Nat} (x y : Expr n) : Prop :=
  ∀ c : Context n 0, Observes (c.fill x) → Observes (c.fill y)

theorem Less.refl {n : Nat} (x : Expr n) : Less x x := fun _ h => h

theorem Less.trans {n : Nat} {x y z : Expr n} (hxy : Less x y) (hyz : Less y z) :
    Less x z := fun c h => hyz c (hxy c h)

theorem Less.observes {x y : Expr 0} (h : Less x y) : Observes x → Observes y := h .hole

theorem Less.fill {n m : Nat} {x y : Expr n} (h : Less x y) (c : Context n m) :
    Less (c.fill x) (c.fill y) := by
  intro outer hx
  simpa only [Context.fill_comp] using h (outer.comp c) (by simpa only [Context.fill_comp] using hx)

theorem Less.app {n : Nat} {f g x y : Expr n} (hfg : Less f g) (hxy : Less x y) :
    Less (.app f x) (.app g y) :=
  (hfg.fill (.appLeft .hole x)).trans (hxy.fill (.appRight g .hole))

theorem Less.join {n : Nat} {f g x y : Expr n} (hfg : Less f g) (hxy : Less x y) :
    Less (.join f x) (.join g y) :=
  (hfg.fill (.joinLeft .hole x)).trans (hxy.fill (.joinRight g .hole))

theorem Less.lam {n : Nat} {x y : Expr (n + 1)} (h : Less x y) : Less (.lam x) (.lam y) :=
  h.fill (.lam .hole)

theorem Less.bind {n : Nat} {x y : Expr (n + 2)} (h : Less x y) : Less (.bind x) (.bind y) :=
  h.fill (.bind .hole)

def ApplicativeLess (x y : Expr 0) : Prop :=
  ∀ args : List (Expr 0), Observes (args.foldl .app x) → Observes (args.foldl .app y)

def ClosedApplicativeLess (x y : Expr 0) : Prop :=
  ∀ args : List (Expr 0), (∀ a ∈ args, a.nameBound = 0) →
    Observes (args.foldl .app x) → Observes (args.foldl .app y)

theorem Less.applicative {x y : Expr 0} (h : Less x y) : ApplicativeLess x y := by
  intro args
  induction args generalizing x y with
  | nil => exact h.observes
  | cons a as ih => exact ih (h.app (.refl a))

theorem exposes_foldl_app {next last : Nat} (f : Expr 0) (args tail : List (Expr 0)) (h : Head) :
    Exposes next (args.foldl .app f) tail last h ↔ Exposes next f (args ++ tail) last h := by
  induction args generalizing f with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih, List.cons_append]
    exact ⟨fun run => by cases run with | app run => exact run, Exposes.app⟩

end Hstar.GenericABind
