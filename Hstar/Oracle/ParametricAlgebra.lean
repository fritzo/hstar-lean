module

public import Hstar.Oracle.ProgramBeta

/-! # Equational semantics used for changing the interpretation of codes -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}
namespace Translation
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "U" => Finite.unc
namespace Parametric

/-- The laws used by a translated source derivation are preserved by products. -/
structure Actions (o : Ops A) : Prop where
  identity : ∀ x, o.post I x = x
  dot : ∀ f g x, o.post (f ◆ g) x = o.post f (o.post g x)
  sub : ∀ f g x, o.post (pointwise f g) x = o.ap (o.post f x) (o.post g x)
  const : ∀ f x, o.post (K ▹ f) x = o.const f
  push_at : ∀ f g x, o.post (push f g) x = couple o (o.post f x) (o.post g x)
  couple_first : ∀ x y, o.post first (couple o x y) = x
  couple_second : ∀ x y, o.post second (couple o x y) = y
  beta : ∀ t x y, o.ap (o.post (U ▹ t) x) y = o.post t (couple o y x)

theorem actions (m : Interprets o s) (d : core b ⊆ s) : Actions o :=
  ⟨m.identity,m.dot,m.sub,m.const,m.push_at,m.couple_first d,m.couple_second d,m.beta d⟩

variable {B : Type} {p : Ops B}

def zip (o : Ops A) (p : Ops B) : Ops (A × B) where
  post t x := (o.post t x.1,p.post t x.2)
  const t := (o.const t,p.const t)
  ap f x := (o.ap f.1 x.1,p.ap f.2 x.2)

theorem Actions.zip (i : Actions o) (j : Actions p) : Actions (Parametric.zip o p) where
  identity _ := Prod.ext (i.identity _) (j.identity _)
  dot _ _ _ := Prod.ext (i.dot ..) (j.dot ..)
  sub _ _ _ := Prod.ext (i.sub ..) (j.sub ..)
  const _ _ := Prod.ext (i.const ..) (j.const ..)
  push_at _ _ _ := Prod.ext (i.push_at ..) (j.push_at ..)
  couple_first _ _ := Prod.ext (i.couple_first ..) (j.couple_first ..)
  couple_second _ _ := Prod.ext (i.couple_second ..) (j.couple_second ..)
  beta _ _ _ := Prod.ext (i.beta ..) (j.beta ..)

end Parametric
end Translation
end Hstar.Observation.Completion.Reflection.FirstOrder
