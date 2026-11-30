module

public import Hstar.GenericABind.ReplayFields
import Hstar.GenericABind.ProjectionScope

/-! A projected payload is portable to any later fresh supply. Only its
live assignment below the original supply is shared with its caller. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Code)

private def shiftNames (base next : Nat) (i : Nat) : Nat :=
  if i < base then i else i + (next - base)

private theorem shiftNames_injective (base next : Nat) : Function.Injective (shiftNames base next) := by
  intro i j h
  unfold shiftNames at h
  split at h <;> split at h <;> omega

private def CodeAssignment.shift (base next : Nat) (old localEnv : CodeAssignment) : CodeAssignment
  | .retract a => if a < next then old (.retract a) else localEnv (.retract (a - (next - base)))
  | .sec a => if a < next then old (.sec a) else localEnv (.sec (a - (next - base)))
  | .rigid a => if a < next then old (.rigid a) else localEnv (.rigid (a - (next - base)))

theorem projectedPayloads_weaken {ps : List PairChoice} {env : CodeAssignment} {base next a : Nat}
    {m : Expr 0} {p : Code} (h : p ∈ projectedPayloads ps env base a m)
    (he : env.Admissible) (hm : LiveAt base m) (ha : a < base) (hb : base ≤ next) :
    p ∈ projectedPayloads ps env next a m := by
  obtain ⟨mid, bs, payload, fields, world, run, hlen, hadm, hagree, hp⟩ := h
  let ρ := shiftNames base next
  let world' := CodeAssignment.shift base next env world
  have hfixed (i : Nat) (hi : i < base) : ρ i = i := by simp [ρ, shiftNames, hi]
  have hshift (i : Nat) (hi : base ≤ i) : ρ i = i + (next - base) := by
    simp [ρ, shiftNames, Nat.not_lt_of_ge hi]
  have hseq (i : Nat) (hi : base ≤ i) : ρ (i + 1) = ρ i + 1 := by
    rw [hshift _ (by omega), hshift _ hi]
    omega
  have hrun := run.relabel ρ (shiftNames_injective base next) (fun i hi _ => hseq i hi)
  rw [hshift base (Nat.le_refl _), Nat.add_sub_of_le hb, hm.relabel_eq hfixed] at hrun
  have hrun' : Exposes next m [] (ρ mid)
      ⟨bs.map ρ, some (.sec a), payload.relabel ρ :: fields.map (Expr.relabel ρ)⟩ := by
    simpa only [Head.relabel, Option.map_some, Atom.relabel, List.map_nil, List.map_cons,
      hfixed a ha] using hrun
  have world_adm : world'.Admissible := by
    intro i
    by_cases hlt : i < next
    · simpa only [world', CodeAssignment.shift, hlt, ite_true] using he i
    · simpa only [world', CodeAssignment.shift, hlt, ite_false] using hadm (i - (next - base))
  have world_agree (atom : Atom) (hlt : atom.index < next) : world' atom = env atom := by
    cases atom <;> simp only [Atom.index] at hlt <;> simp only [world', CodeAssignment.shift, hlt, ite_true]
  have world_rel (atom : Atom) : world' (atom.relabel ρ) = world atom := by
    by_cases hlt : atom.index < base
    · have hfix : atom.relabel ρ = atom := by
        cases atom <;> simp only [Atom.index] at hlt <;> simp only [Atom.relabel, hfixed _ hlt]
      rw [hfix, world_agree _ (Nat.lt_of_lt_of_le hlt hb), hagree _ hlt]
    · have hi : base ≤ atom.index := Nat.le_of_not_gt hlt
      have hn : ¬ atom.index + (next - base) < next := by omega
      cases atom <;> simp only [Atom.index] at hi hn <;>
        simp only [Atom.relabel, hshift _ hi, world', CodeAssignment.shift, hn, ite_false, Nat.add_sub_cancel]
  obtain ⟨t, ht, rfl⟩ := hp
  have hr := CodeProjection.relabel ht ρ world_rel
  rw [Expr.relabel_round (shiftNames_injective base next)] at hr
  exact ⟨ρ mid, bs.map ρ, payload.relabel ρ, fields.map (Expr.relabel ρ), world', hrun',
    by simpa only [List.length_map] using hlen, world_adm, world_agree, .ofProjection hr⟩

end Hstar.GenericABind
