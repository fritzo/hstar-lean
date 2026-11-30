module

public import Hstar.Cut.Decoration
public import Hstar.Mask.Rank

/-!
# Shared projection chains

Successive refinements retain nested projection nodes in program syntax.
Their semantic composite is one finite eta projection. Chains are closed
syntax, so the same choice can be reused outside a lambda's extended scope.
-/

@[expose] public section

namespace Hstar

open Observation (Behavior)

def MaskChain.projection : List EtaProjection → EtaProjection
  | [] => .identity
  | p :: ps => p.compose (projection ps)

def CutProgram.chain {n : Nat} : List EtaProjection → CutProgram n → CutProgram n
  | [], t => t
  | p :: ps, t => .cut p (chain ps t)

theorem CutProgram.denote_chain {n : Nat} (ps : List EtaProjection) (t : CutProgram n)
    (env : Fin n → Behavior) : (chain ps t).denote env =
      Observation.Behavior.app (MaskChain.projection ps).denote (t.denote env) := by
  induction ps with
  | nil => exact (Observation.Behavior.identity_apply _).symm
  | cons p ps ih =>
    rw [chain, denote_cut, ih, MaskChain.projection, EtaProjection.denote_compose,
      Observation.Behavior.comp_apply]

theorem CutProgram.chain_append {n : Nat} (ps qs : List EtaProjection) (t : CutProgram n) :
    chain (ps ++ qs) t = chain ps (chain qs t) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact congrArg (CutProgram.cut p) ih

theorem CutProgram.rename_chain {n m : Nat} (ps : List EtaProjection) (t : CutProgram n)
    (ρ : Fin n → Fin m) : (chain ps t).rename ρ = chain ps (t.rename ρ) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact congrArg (CutProgram.cut p) ih

theorem CutProgram.subst_chain {n m : Nat} (ps : List EtaProjection) (t : CutProgram n)
    (σ : Fin n → CutProgram m) : (chain ps t).subst σ = chain ps (t.subst σ) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact congrArg (CutProgram.cut p) ih

def CutDecoration.chain {n : Nat} {t u : CutProgram n} (ps : List EtaProjection)
    (d : CutDecoration t u) : CutDecoration (CutProgram.chain ps t) (CutProgram.chain ps u) :=
  match ps with
  | [] => d
  | p :: ps => .cut p (CutDecoration.chain ps d)

def CutDecoration.rootChain {n : Nat} (ps : List EtaProjection) (t : CutProgram n) :
    CutDecoration t (CutProgram.chain ps t) :=
  match ps with
  | [] => refl t
  | p :: ps => .mask p (rootChain ps t)

def MaskChain.Ranked (depth : Nat) (ps : List EtaProjection) : Prop :=
  ∀ p ∈ ps, Observation.Behavior.MaskRank depth p.denote

theorem MaskChain.rank_projection {depth : Nat} {ps : List EtaProjection} (h : Ranked depth ps) :
    Observation.Behavior.MaskRank depth (projection ps).denote := by
  induction ps with
  | nil => exact Observation.Behavior.MaskRank.identity _
  | cons p ps ih =>
    rw [projection, EtaProjection.denote_compose]
    exact (h p (by simp)).comp (ih (fun p hp => h p (by simp [hp])))

theorem MaskChain.Ranked.append {depth : Nat} {ps qs : List EtaProjection}
    (hp : Ranked depth ps) (hq : Ranked depth qs) : Ranked depth (ps ++ qs) := by
  intro p h
  rcases List.mem_append.mp h with h | h
  · exact hp p h
  · exact hq p h

theorem MaskChain.Ranked.nil (depth : Nat) : Ranked depth [] := by
  intro p h
  cases h

theorem MaskChain.Ranked.cons {depth : Nat} {p : EtaProjection} {ps : List EtaProjection}
    (hp : Observation.Behavior.MaskRank depth p.denote) (hs : Ranked depth ps) :
    Ranked depth (p :: ps) := by
  intro q h
  rcases List.mem_cons.mp h with h | h
  · subst q; exact hp
  · exact hs q h

end Hstar
