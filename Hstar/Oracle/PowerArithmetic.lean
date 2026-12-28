module

public import Hstar.Oracle.PowerOrder

/-! # Arithmetical and impredicative comprehension from membership beta

A two-sorted Hilbert proof compiles to predicate inclusions. The source
comprehension axiom has an existential conclusion with a fresh set variable.
Only its translation introduces the name of the defining predicate.
-/

@[expose] public section
namespace Hstar.Power
open Base
variable {Γ : Ctx} {s : Base} {l : Scope} {p q r : Pred Γ}

/-- In context n, X, Γ compare n ∈ X with the body in context n, Γ. -/
def describes (b : Pred (num :: Γ)) : Pred (sets :: Γ) :=
  .all num (iffOf (extn head) (ren (upRen num (fun i => .there i)) b))

def comprehension (b : Pred (num :: Γ)) : Pred Γ :=
  someOf sets (describes b)

def Inc.implies (d : Inc l p q) : Inc l one (.imp p q) :=
  .curry (.cut (.right _ _) d)

def Inc.applyImp (f : Inc l r (.imp p q)) (a : Inc l r p) : Inc l r q :=
  .cut (.glb (.refl _) a) (.uncurry f)

def Inc.witness {b : Pred (s :: Γ)} (a : Term Γ s) :
    Inc l (atTerm b a) (someOf s b) :=
  .curry (.cut (.glb (.right _ _) (.left _ _)) (.uncurry (.specialize (neg b) a)))

def Inc.comprehend (b : Pred (num :: Γ)) (h : Allowed l b) :
    Inc l one (comprehension b) := by
  refine .cut ?_ (.witness (b := describes b) (.name b))
  change Inc l one (.all num (iffOf (extn (.name b))
    (sub (upSub num (plug (.name b))) (ren (upRen num (fun i => .there i)) b))))
  rw [at_under]
  exact .rightAdj (.glb (.implies (.betaL b h)) (.implies (.betaR b h)))

/-- A classical Hilbert calculus. Set equality abbreviates pointwise equivalence.
Number order is definable using addition and successor. -/
inductive Hilbert (Ax : (Γ : Ctx) → Pred Γ → Type) : {Γ : Ctx} → Pred Γ → Type where
  | k {Γ : Ctx} (p q : Pred Γ) : Hilbert Ax (.imp p (.imp q p))
  | dist {Γ : Ctx} (p q r : Pred Γ) :
      Hilbert Ax (.imp (.imp p (.imp q r)) (.imp (.imp p q) (.imp p r)))
  | dne {Γ : Ctx} (p : Pred Γ) : Hilbert Ax (.imp (neg (neg p)) p)
  | pair {Γ : Ctx} (p q : Pred Γ) : Hilbert Ax (.imp p (.imp q (.meet p q)))
  | left {Γ : Ctx} (p q : Pred Γ) : Hilbert Ax (.imp (.meet p q) p)
  | right {Γ : Ctx} (p q : Pred Γ) : Hilbert Ax (.imp (.meet p q) q)
  | mp {Γ : Ctx} {p q : Pred Γ} : Hilbert Ax (.imp p q) → Hilbert Ax p → Hilbert Ax q
  | instN {Γ : Ctx} (b : Pred (num :: Γ)) (a : Term Γ num) :
      Hilbert Ax (.imp (.all num b) (atTerm b a))
  | instS {Γ : Ctx} (b : Pred (sets :: Γ)) (i : Var Γ sets) :
      Hilbert Ax (.imp (.all sets b) (atTerm b (.var i)))
  | distAll {Γ : Ctx} {s : Base} (a b : Pred (s :: Γ)) :
      Hilbert Ax (.imp (.all s (.imp a b)) (.imp (.all s a) (.all s b)))
  | vac {Γ : Ctx} (s : Base) (p : Pred Γ) : Hilbert Ax (.imp p (.all s (wk s p)))
  | generalize {Γ : Ctx} {s : Base} {p : Pred (s :: Γ)} :
      Hilbert Ax p → Hilbert Ax (.all s p)
  | eqRefl {Γ : Ctx} (a : Term Γ num) : Hilbert Ax (.eq a a)
  | replace {Γ : Ctx} (a b : Term Γ num) (p : Pred (num :: Γ)) :
      Hilbert Ax (.imp (.eq a b) (.imp (atTerm p b) (atTerm p a)))
  | disjoint {Γ : Ctx} (a : Term Γ num) : Hilbert Ax (neg (.eq (.succ a) .zero))
  | injective {Γ : Ctx} (a b : Term Γ num) : Hilbert Ax (.imp (.eq (.succ a) (.succ b)) (.eq a b))
  | addZ {Γ : Ctx} (a : Term Γ num) : Hilbert Ax (.eq (.add a .zero) a)
  | addS {Γ : Ctx} (a b : Term Γ num) : Hilbert Ax (.eq (.add a (.succ b)) (.succ (.add a b)))
  | mulZ {Γ : Ctx} (a : Term Γ num) : Hilbert Ax (.eq (.mul a .zero) .zero)
  | mulS {Γ : Ctx} (a b : Term Γ num) : Hilbert Ax (.eq (.mul a (.succ b)) (.add (.mul a b) a))
  | extra {Γ : Ctx} {p : Pred Γ} : Ax Γ p → Hilbert Ax p

def compile {Ax : (Γ : Ctx) → Pred Γ → Type}
    (rules : ∀ {Γ : Ctx} {p : Pred Γ}, Ax Γ p → Inc l one p)
    {Γ : Ctx} {p : Pred Γ} : Hilbert Ax p → Inc l one p
  | .k _ _ => .implies (.curry (.left _ _))
  | .dist _ _ _ =>
    .implies (.curry (.curry (.applyImp
      (.applyImp (.cut (.left _ _) (.left _ _)) (.right _ _))
      (.applyImp (.cut (.left _ _) (.right _ _)) (.right _ _)))))
  | .dne _ => .implies (.classical _)
  | .pair _ _ => .implies (.curry (.refl _))
  | .left _ _ => .implies (.left _ _)
  | .right _ _ => .implies (.right _ _)
  | .mp f x => .applyImp (compile rules f) (compile rules x)
  | .instN b a => .implies (.specialize b a)
  | .instS b i => .implies (.specialize b (.var i))
  | .distAll a b => .implies (.curry (.rightAdj
      (.applyImp (.cut (.left _ _) (.counit (.imp a b))) (.cut (.right _ _) (.counit a)))))
  | .vac _ _ => .implies (.rightAdj (.refl _))
  | .generalize d => .rightAdj (compile rules d)
  | .eqRefl a => .eqRefl a
  | .replace a b p => .implies (.curry (.replace a b p))
  | .disjoint a => .implies (.disjoint a)
  | .injective a b => .implies (.injective a b)
  | .addZ a => .addZ a
  | .addS a b => .addS a b
  | .mulZ a => .mulZ a
  | .mulS a b => .mulS a b
  | .extra ax => rules ax

inductive SetAx (l : Scope) : (Γ : Ctx) → Pred Γ → Type where
  | induct {Γ : Ctx} (i : Var Γ sets) : SetAx l Γ (inductionLaw (.var i))
  | collect {Γ : Ctx} (b : Pred (num :: Γ)) : Allowed l b → SetAx l Γ (comprehension b)

abbrev Deriv (l : Scope) {Γ : Ctx} (p : Pred Γ) := Hilbert (SetAx l) p

def setRules {Γ : Ctx} {p : Pred Γ} : SetAx l Γ p → Inc l one p
  | .induct i => .induct (.var i)
  | .collect b h => .comprehend b h

def interpretACA (d : Deriv .arithmetic p) : Inc .arithmetic one p := compile setRules d

def interpretZ2 (d : Deriv .full p) : Inc .full one p := compile setRules d

theorem Deriv.sound (d : Deriv l p) (ρ : Env Γ) : Holds ρ p :=
  (compile setRules d).sound ρ id

theorem consistent : IsEmpty (Inc l (one (Γ := Γ)) .bot) :=
  ⟨fun d => d.sound (fun {s} _ => by cases s <;> first | exact 0 | exact fun _ => False) id⟩

end Hstar.Power
