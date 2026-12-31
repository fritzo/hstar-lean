module

public import Hstar.KernelQuote.Expression
public import Mathlib.Logic.Function.Iterate

/-! # Readback into canonical Lean binders and checking in a fixed signature -/

@[expose] public section
namespace Hstar.KernelQuote

/-- The local position is needed only for rebuilding the kernel's own expression. -/
abbrev Reader (α : Type) := α → Sum Input Nat

def deeper {α : Type} (r : Reader α) : Reader (Option α)
  | none => .inr 0
  | some x => (r x).map id Nat.succ

variable {α : Type}

def readLevel (r : Reader α) : Nat → Expr α → Option Lean.Level
  | 0, _ => none
  | _+1, .var x => do
    let .inl (.universeParam n) := r x | none
    return .param n
  | _+1, .const t => if t = .k then some .zero else none
  | k+1, e => do
    match ← untag e with
    | (0,x) => return .succ (← readLevel r k x)
    | (1,x) =>
      let (a,b) ← unpair x
      return .max (← readLevel r k a) (← readLevel r k b)
    | (2,x) =>
      let (a,b) ← unpair x
      return .imax (← readLevel r k a) (← readLevel r k b)
    | _ => none

def readLevels (r : Reader α) : Nat → Expr α → Option (List Lean.Level)
  | 0, _ => none
  | _+1, .const t => if t = .k then some [] else none
  | k+1, e => do
    let (a,b) ← unpair e
    return (← readLevel r k a) :: (← readLevels r k b)

def readExpr {β : Type} (r : Reader β) : Nat → Expr β → Option Lean.Expr
  | 0, _ => none
  | _+1, .var x => do
    let .inr i := r x | none
    return .bvar i
  | k+1, e => do
    match ← untag e with
    | (0,x) => return .sort (← readLevel r k x)
    | (1,x) =>
      let (.var a,u) ← unpair x | none
      let .inl (.constant n) := r a | none
      return .const n (← readLevels r k u)
    | (2,x) =>
      let (a,b) ← unpair x
      return .app (← readExpr r k a) (← readExpr r k b)
    | (3,x) =>
      let (a,f) ← unpair x
      return .lam .anonymous (← readExpr r k a) (← readExpr (deeper r) k (← openBody f)) .default
    | (4,x) =>
      let (a,f) ← unpair x
      return .forallE .anonymous (← readExpr r k a) (← readExpr (deeper r) k (← openBody f)) .default
    | (5,x) =>
      let (a,v) ← unpair x
      let (y,b) ← unpair v
      let (z,f) ← unpair b
      let flag ← boolean.check (← undata z)
      return .letE .anonymous (← readExpr r k a) (← readExpr r k y)
        (← readExpr (deeper r) k (← openBody f)) flag
    | (6,x) => return .lit (← literal.check (← undata x))
    | (7,x) =>
      let (.var a,y) ← unpair x | none
      let .inl (.projection n i) := r a | none
      return .proj n i (← readExpr r k y)
    | _ => none

def trial (goal : Lean.ConstantVal) (proof : Lean.Expr) : Lean.Declaration :=
  .thmDecl ⟨goal,proof,[goal.name]⟩

def accepts (env : Lean.Kernel.Environment) (fuel depth : USize)
    (goal : Lean.ConstantVal) (proof : Lean.Expr) : Bool :=
  (env.addDeclCore fuel depth (trial goal proof) none).isOk

namespace Signature

/-- Require the canonical spelling on arbitrary submitted programs. -/
def decode (s : Signature) (n : Nat) (p : Program) : Option Lean.Expr := do
  let e ← readExpr .inl n (← unlink s.inputs p)
  if s.quote e = some p then return e else none

theorem canonical {s : Signature} {n : Nat} {p : Program} {e : Lean.Expr}
    (h : s.decode n p = some e) : s.quote e = some p := by
  unfold decode at h
  obtain ⟨a,_,j⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b,_,k⟩ := Option.bind_eq_some_iff.mp j
  split at k
  · cases Option.some.inj k
    assumption
  contradiction

def replay (s : Signature) (env : Lean.Kernel.Environment) (fuel depth : USize)
    (g p : Program) : Bool :=
  match s.decode depth.toNat g, s.decode depth.toNat p with
  | some t, some x => accepts env fuel depth ⟨s.name,s.universes,t⟩ x
  | _, _ => false

theorem replay_iff (s : Signature) (env : Lean.Kernel.Environment) (fuel depth : USize)
    (g p : Program) :
    s.replay env fuel depth g p = true ↔
    ∃ t x, s.decode depth.toNat g = some t ∧ s.decode depth.toNat p = some x ∧
      accepts env fuel depth ⟨s.name,s.universes,t⟩ x = true := by
  unfold replay
  cases s.decode depth.toNat g <;> cases s.decode depth.toNat p <;> simp

end Signature

/-- The two host passes agree on which variables are local. -/
private structure Aligned (s : Scope α) (r : Reader α) : Prop where
  free : ∀ p, r (s.global p) = .inl p
  bound : ∀ i x, s.locals[i]? = some x → r x = .inr i

private theorem Aligned.enter {s : Scope α} {r : Reader α} (h : Aligned s r) :
    Aligned (s.enter some none) (deeper r) := by
  refine ⟨fun p => by simp [Scope.enter,deeper,h.free],?_⟩
  rintro (_|i) x e
  · cases Option.some.inj e
    rfl
  simp only [Scope.enter,List.getElem?_cons_succ,List.getElem?_map,Option.map_eq_some_iff] at e
  obtain ⟨v,g,rfl⟩ := e
  simp [deeper,h.bound i v g]

private theorem level_back {s : Scope α} {r : Reader α} (h : Aligned s r)
    {x : Lean.Level} {t : Expr α} (e : level s x = some t)
    {n : Nat} (b : sizeOf x < n) : readLevel r n t = some x := by
  induction x generalizing n t with
  | zero =>
    cases Option.some.inj e
    cases n with
    | zero => omega
    | succ => rfl
  | mvar => contradiction
  | param =>
    cases Option.some.inj e
    cases n with
    | zero => omega
    | succ => simp [readLevel,h.free]
  | succ x i =>
    simp only [level,Bind.bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at e
    obtain ⟨a,d,rfl⟩ := e
    cases n with
    | zero => omega
    | succ k =>
      simp only [Lean.Level.succ.sizeOf_spec] at b
      rw [readLevel] <;> try exact fun _ e => nomatch e
      simp [tag_back,i d (n := k) (by omega)]
  | max x y i j | imax x y i j =>
    simp only [level,Bind.bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at e
    obtain ⟨a,d,c,g,rfl⟩ := e
    cases n with
    | zero => omega
    | succ k =>
      simp at b
      rw [readLevel] <;> try exact fun _ e => nomatch e
      simp [tag_back,pair_back,i d (n := k) (by omega),j g (n := k) (by omega)]

private theorem levels_back {s : Scope α} {r : Reader α} (h : Aligned s r)
    {xs : List Lean.Level} {t : Expr α} (e : levels s xs = some t)
    {n : Nat} (b : sizeOf xs < n) : readLevels r n t = some xs := by
  induction xs generalizing n t with
  | nil =>
    cases Option.some.inj e
    cases n with
    | zero => omega
    | succ => rfl
  | cons x xs i =>
    simp only [levels,Bind.bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at e
    obtain ⟨a,d,c,g,rfl⟩ := e
    cases n with
    | zero => omega
    | succ k =>
      simp only [List.cons.sizeOf_spec] at b
      rw [readLevels] <;> try exact fun _ e => nomatch e
      simp [pair_back,level_back h d (n := k) (by omega),i g (n := k) (by omega)]

/-- The precise quotient. In particular the let flag and universe instantiations survive. -/
def canonical : Lean.Expr → Lean.Expr
  | .app f x => .app (canonical f) (canonical x)
  | .lam _ a b _ => .lam .anonymous (canonical a) (canonical b) .default
  | .forallE _ a b _ => .forallE .anonymous (canonical a) (canonical b) .default
  | .letE _ a x b d => .letE .anonymous (canonical a) (canonical x) (canonical b) d
  | .mdata _ x => canonical x
  | .proj n i x => .proj n i (canonical x)
  | x => x

theorem translate_canonical (s : Scope α) (x : Lean.Expr) :
    translate s (canonical x) = translate s x := by
  induction x generalizing α <;> simp [canonical,translate,bind, *]

private theorem check_put {A : Type} (c : Codec A) (x : A) :
    c.check (c.put x) = some x := (c.check_iff _ _).mpr rfl

private theorem read_back {s : Scope α} {r : Reader α} (h : Aligned s r)
    {x : Lean.Expr} {t : Expr α} (e : translate s x = some t)
    {n : Nat} (b : sizeOf x < n) : readExpr r n t = some (canonical x) := by
  induction x generalizing α n with
  | fvar | mvar => contradiction
  | mdata d x i => exact i h e (by simp at b; omega)
  | bvar i =>
    obtain ⟨a,z,rfl⟩ := Option.map_eq_some_iff.mp e
    cases n with
    | zero => omega
    | succ => simp [canonical,readExpr,h.bound i a z]
  | lit a =>
    cases Option.some.inj e
    cases n with
    | zero => omega
    | succ =>
      rw [readExpr] <;> try exact fun _ e => nomatch e
      simp [tag_back,data_back,check_put,canonical]
  | sort u =>
    simp only [translate,Bind.bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at e
    obtain ⟨a,d,rfl⟩ := e
    cases n with
    | zero => omega
    | succ k =>
      simp at b
      rw [readExpr] <;> try exact fun _ e => nomatch e
      simp [tag_back,level_back h d (n := k) (by omega),canonical]
  | const c us =>
    simp only [translate,Bind.bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at e
    obtain ⟨a,d,rfl⟩ := e
    cases n with
    | zero => omega
    | succ k =>
      simp at b
      rw [readExpr] <;> try exact fun _ e => nomatch e
      simp [tag_back,pair_back,h.free,levels_back h d (n := k) (by omega),canonical]
  | app f x i j =>
    simp only [translate,Bind.bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at e
    obtain ⟨a,d,c,g,rfl⟩ := e
    cases n with
    | zero => omega
    | succ k =>
      simp at b
      rw [readExpr] <;> try exact fun _ e => nomatch e
      simp [tag_back,pair_back,i h d (n := k) (by omega),j h g (n := k) (by omega),canonical]
  | lam _ a b' _ i j | forallE _ a b' _ i j =>
    simp only [translate,Bind.bind,bind,pure,Option.bind_eq_some_iff,Functor.map,
      Option.map_eq_some_iff,Option.some.injEq] at e
    obtain ⟨u,d,_,⟨v,g,rfl⟩,rfl⟩ := e
    cases n with
    | zero => omega
    | succ k =>
      simp at b
      rw [readExpr] <;> try exact fun _ e => nomatch e
      simp [tag_back,pair_back,open_abstract,i h d (n := k) (by omega),
        j h.enter g (n := k) (by omega),canonical]
  | letE _ a v b' flag i j l =>
    simp only [translate,Bind.bind,bind,pure,Option.bind_eq_some_iff,Functor.map,
      Option.map_eq_some_iff,Option.some.injEq] at e
    obtain ⟨u,d,w,y,_,⟨z,g,rfl⟩,rfl⟩ := e
    cases n with
    | zero => omega
    | succ k =>
      simp at b
      rw [readExpr] <;> try exact fun _ e => nomatch e
      simp [tag_back,pair_back,data_back,check_put,open_abstract,i h d (n := k) (by omega),
        j h y (n := k) (by omega),l h.enter g (n := k) (by omega),canonical]
  | proj _ _ x i =>
    simp only [translate,Bind.bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at e
    obtain ⟨a,d,rfl⟩ := e
    cases n with
    | zero => omega
    | succ k =>
      simp at b
      rw [readExpr] <;> try exact fun _ e => nomatch e
      simp [tag_back,pair_back,h.free,i h d (n := k) (by omega),canonical]

theorem roundtrip {s : Signature} {x : Lean.Expr} {p : Program} (e : s.quote x = some p)
    {n : Nat} (h : sizeOf x < n) : s.decode n p = some (canonical x) := by
  obtain ⟨u,i,j⟩ := Option.bind_eq_some_iff.mp e
  have a : Aligned ⟨id,[]⟩ Sum.inl :=
    ⟨fun _ => rfl,fun _ _ k => by simp at k⟩
  have q : s.quote (canonical x) = some p := by
    rw [Signature.quote,translate_canonical]
    exact e
  simp [Signature.decode,unlink_link j,read_back a i h,q]

theorem exact_erasure {s : Signature} {x y : Lean.Expr} {p q : Program}
    (i : s.quote x = some p) (j : s.quote y = some q) :
    p = q ↔ canonical x = canonical y := by
  constructor
  · rintro rfl
    let n := max (sizeOf x) (sizeOf y) + 1
    exact Option.some.inj ((roundtrip i (n := n) (by unfold n; omega)).symm.trans
      (roundtrip j (n := n) (by unfold n; omega)))
  intro h
  unfold Signature.quote at i j
  rw [← translate_canonical _ x,h,translate_canonical,j] at i
  exact (Option.some.inj i).symm

theorem replay_quoted {s : Signature} {x y : Lean.Expr} {p q : Program}
    (i : s.quote x = some p) (j : s.quote y = some q)
    (env : Lean.Kernel.Environment) (fuel depth : USize)
    (a : sizeOf x < depth.toNat) (b : sizeOf y < depth.toNat) :
    s.replay env fuel depth p q =
    accepts env fuel depth ⟨s.name,s.universes,canonical x⟩ (canonical y) := by
  rw [Signature.replay,roundtrip i a,roundtrip j b]

/-! ## Replay is stable under addition of dependencies -/

theorem decode_cons (s : Signature) (i : Input) (n : Nat) (p : Program) :
    (s.prepend i).decode n (weakenProgram p) = s.decode n p := by
  have k : unlink (s.prepend i).inputs (weakenProgram p) = unlink s.inputs p := by
    simp [Signature.prepend,unlink,supply_closed]
  simp only [Signature.decode,k,quote_cons]

theorem replay_cons (s : Signature) (i : Input) (env : Lean.Kernel.Environment) (fuel depth : USize)
    (g p : Program) : (s.prepend i).replay env fuel depth (weakenProgram g) (weakenProgram p) =
      s.replay env fuel depth g p := by
  simp only [Signature.replay,decode_cons]
  rfl

/-- Later proof candidates can extend the shared interface without rewriting
old terms. The same constant wrappers preserve all answers, including rejection. -/
theorem replay_append (g : Lean.ConstantVal) (xs ys : List Lean.Expr) :
    let s := interface g xs
    let t := interface g (xs ++ ys)
    let lift := weakenProgram^[t.inputs.length - s.inputs.length]
    (∀ e p, t.quote e = some (lift p) ↔ s.quote e = some p) ∧
    ∀ env fuel depth a b, t.replay env fuel depth (lift a) (lift b) = s.replay env fuel depth a b := by
  obtain ⟨extra,h⟩ := interface_append g xs ys
  rw [h]
  clear h
  generalize interface g xs = s
  have len : ∀ xs : List Input, (xs.foldr (fun i t => t.prepend i) s).inputs.length =
      xs.length + s.inputs.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons]
      change (_ :: _).length = _
      rw [List.length_cons,ih,List.length_cons,Nat.succ_add]
  dsimp only
  rw [len,Nat.add_sub_cancel]
  induction extra with
  | nil => exact ⟨fun _ _ => Iff.rfl, fun _ _ _ _ _ => rfl⟩
  | cons i l ih =>
    simp only [List.foldr_cons,List.length_cons,Function.iterate_succ_apply',quote_cons,replay_cons]
    exact ih

end Hstar.KernelQuote
