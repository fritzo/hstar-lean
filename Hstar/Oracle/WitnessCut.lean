module

public import Hstar.Oracle.FlatRules

/-! # Discharging a rejection by exhibiting an environment-dependent witness -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Flat

open Sequent Shallow
variable {U : Type} [Frame U] {r : U → U → Prop}
local notation "D" => Sequent.basis U

theorem Steps.supply (c : Steps r) {q : U} (w : U) (k : r q q)
    (v : r ((D).all q) ((D).dot q ((D).push w (D).i))) :
    r ((D).all q) (failure U) := by
  have a := c.form k
  have e := (c.freshOn a k).mp a
  have j := c.pull e ((D).push w (D).i)
  simp only [repack,(D).push_dot,(D).assoc,(D).hd_push,(D).tl_push,(D).right,
    failure,(D).atom_dot,(D).constant] at j
  exact c.trans (c.meet a v) j

end Hstar.Observation.Completion.Reflection.Flat
