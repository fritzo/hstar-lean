module

public import Hstar.Oracle.ParametricRequest
import Hstar.Oracle.FreeGuardMono

/-! # Fixed projections in the induction principle for full arithmetic
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Pairs
open LocalData (Syntax term)
open Reflection.Finite (Alphabet)
open Delta (alphabet Program code red)
variable {a : Alphabet}

def Induct (a : Alphabet) (r : Syntax a → Syntax a → Prop) :=
  let b := basis (Syntax a)
  let l := fst (Syntax a)
  let k := Sequent.snd (Syntax a)
  ∀ p f, r (FixRespect.test b p l k) (b.dot (FixRespect.test b p l k) f) →
    let y := b.ap (term a .leastFixedPoint) f
    r p (b.atom (b.dot y l) (b.dot y k))

local notation "B" => Sequent.basis (Syntax a)
local notation "V" => Bare (Syntax a)
local notation "Y" => term a Term.leastFixedPoint

theorem of_plain {r : Syntax a → Syntax a → Prop} (i : FixRespect.Plain B r Y) :
    Induct a r :=
  fun p f => i p _ _ f

theorem compare {r : Syntax a → Syntax a → Prop} (l : Rules r) (i : Induct a r)
    (e : Loop.Reduction a) : Loop.Compares (entail r) (callback e).tape := by
  apply Theory.compare_pair l _ e
  intro p f _ d
  let u := fst (Syntax a)
  let v := Sequent.snd (Syntax a)
  change r (erase (FixRespect.respects p u v)) (erase ((FixRespect.respects p u v).pull f)) at d
  erw [erase_pull (U := Syntax a) _ f,FixRespect.erase_respects (U := Syntax a) p u v] at d
  rw [entail]
  erw [erase_eq (U := Syntax a)]
  exact i _ _ d

structure Core (a : Alphabet) (r : Syntax a → Syntax a → Prop) : Prop
    extends Rules r where
  sets : ∀ q, r q q → r (Uniform.request a q) (failure (Syntax a))
  fixed : Induct a r

theorem of_uniform {r : Syntax a → Syntax a → Prop} (c : Uniform.Core a r) : Core a r :=
  ⟨c.toRules,c.sets,of_plain c.fixed⟩

variable {r : Program → Program → Prop}

theorem collect (c : Core alphabet r) : Collect r (data alphabet) (member alphabet .j) := by
  have w := compare c.toRules c.fixed red
  refine c.collect_smaller (c.test _ _) (Domain.formed c.toRules _ _) (c.test _ _)
    (Domain.contains_of c.toRules w) ?_
  intro q i
  have z := c.pull (c.sets q i) (Uniform.insert (code (Loop.tape alphabet)) (code Choice.arms))
  let b := basis Program
  rw [Uniform.request_dot,failure,b.atom_dot,b.constant,b.constant] at z
  exact z

theorem compile (c : Core alphabet r) {Γ : Power.Ctx} {p : Power.Pred Γ}
    (i : Power.Deriv .full p) :
    entail r ((sorts alphabet .j).env Γ) ((sorts alphabet .j).lang.translate p) :=
  Theory.compile_of red c.toRules (collect c) (compare c.toRules c.fixed red) i

end Pairs

end Flat

end Hstar.Observation.Completion.Reflection
