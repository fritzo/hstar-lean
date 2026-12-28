module

public import Hstar.Oracle.HornClosure
public import Hstar.Oracle.QLessTrees

/-! # A pure generator from a numerical stream of clauses -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Horn
open ClosedLambda PartrecCompiler QLess.Trees

local notation "ap" => Behavior.app

def Edge.pack (e : Edge) : ℕ := Nat.pair e.left (Nat.pair e.right e.out)

def unpackStep : Behavior :=
  lam2 (v0 ⋆ (cst leftC ⋆ v1) ⋆ (v0 ⋆ (cst leftC ⋆ (cst rightC ⋆ v1)) ⋆
    (cst eqC ⋆ (cst rightC ⋆ (cst rightC ⋆ v1)))))

theorem unpackStep_eq (e : Edge) : ap unpackStep (num e.pack) = step e := by
  apply Behavior.ext
  intro x
  have h : ap (ap unpackStep (num e.pack)) x =
      ap (ap x (ap leftC (num e.pack))) (ap (ap x (ap leftC (ap rightC (num e.pack))))
        (ap eqC (ap rightC (ap rightC (num e.pack))))) := by unfold unpackStep; beta
  rw [h]
  simp only [Edge.pack, left_num, right_num, Nat.unpair_pair]
  unfold step
  beta

def stream (c : Nat.Partrec.Code) := lam1 (cst unpackStep ⋆ (cst (compile c) ⋆ v0))

def Enumerates (c : Nat.Partrec.Code) (f : ℕ → Edge) :=
  ∀ n, c.eval n = Part.some (f n).pack

theorem stream_at {c : Nat.Partrec.Code} {f : ℕ → Edge} (h : Enumerates c f) (n : ℕ) :
    ap (stream c) (num n) = step (f n) := by
  have he : ap (stream c) (num n) = ap unpackStep (ap (compile c) (num n)) := by
    unfold stream
    beta
  rw [he, compile_spec, h n, natCode_val_some, unpackStep_eq]

theorem stream_generator {c : Nat.Partrec.Code} {f : ℕ → Edge} (h : Enumerates c f) :
    embed (ap rows (stream c)) = generator (Set.range f) := by
  apply le_antisymm
  · refine (embed_rows_le _ _).mpr fun i => ?_
    rw [stream_at h]
    exact le_iSup_of_le ⟨f i, i, rfl⟩ le_rfl
  refine iSup_le ?_
  rintro ⟨_, i, rfl⟩
  exact (stream_at h i) ▸ (embed_rows_le _ _).mp le_rfl i

end Hstar.Observation.Completion.Horn
