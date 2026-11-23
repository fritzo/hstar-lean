module

public import Hstar.ConvergenceUndecidable
public import Hstar.PlotkinComputable

/-!
# From recursively enumerable sets to SKJ

This is the only place the Plotkin development meets the natural numbers, because
Mathlib's computability is stated on them. A program converts codes to numerals,
so every r.e. set of codes is semidecided in SKJ.
-/

@[expose] public noncomputable section

namespace Hstar.PlotkinFlat

open Observation Observation.Behavior
open Hstar.Plotkin (idB id_app)
open Hstar.ClosedLambda
open scoped Hstar.ClosedLambda
open Hstar.PartrecCompiler (num natCode encodeTerm compile compile_spec pairC pair_num strictSucc
  strictSucc_num natCode_val_none)

/-- `\r x y. pair (r x) (r y) + 3`. -/
def encNode : Behavior := lam3 (cst strictSucc ⋆ (cst strictSucc ⋆ (cst strictSucc
  ⋆ (cst pairC ⋆ (v2 ⋆ v1) ⋆ (v2 ⋆ v0)))))

/-- `\r c. c 0 1 2 (encNode r)`. -/
def encStep : Behavior := lam2 (v0 ⋆ cst (num 0) ⋆ cst (num 1) ⋆ cst (num 2) ⋆ (cst encNode ⋆ v1))

/-- Converts a code to the numeral of its `encodeTerm`. -/
def encP : Behavior := fixed encStep

theorem encP_quote (t : Term) : app encP (quote t) = num (encodeTerm t) := by
  have hu (c : Behavior) : app encP c =
      caseOf c (num 0) (num 1) (num 2) (app encNode encP) := by
    rw [encP, fixed_app]
    unfold encStep caseOf; beta
  induction t with
  | s => rw [hu, case_s]; rfl
  | k => rw [hu, case_k]; rfl
  | j => rw [hu, case_j]; rfl
  | app x y ihx ihy =>
      have hn : app (app (app encNode encP) (quote x)) (quote y) =
          app strictSucc (app strictSucc (app strictSucc
            (app (app pairC (app encP (quote x))) (app encP (quote y))))) := by
        unfold encNode; beta
      rw [hu, case_app, hn, ihx, ihy, pair_num, strictSucc_num, strictSucc_num, strictSucc_num]
      rfl

/-- `\g c. g (enc c) I BOT`. -/
def reGuard : Behavior := lam2 (v1 ⋆ (cst encP ⋆ v0) ⋆ cst idB ⋆ cst ⊥)

/-- Every r.e. set of codes is semidecided by a closed SKJ program. -/
theorem semidecides_of_re {W : Term → Prop}
    (h : REPred fun n => ∃ t, encodeTerm t = n ∧ W t) : ∃ w, Semidecides w W := by
  have hpart : Nat.Partrec fun n =>
      (Part.assert (∃ t, encodeTerm t = n ∧ W t) fun _ => Part.some ()).map fun _ => 0 :=
    Partrec.nat_iff.mp (Partrec.map h (Computable.const 0).to₂)
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hpart
  refine ⟨app reGuard (compile c), fun t => ?_⟩
  have happ : app (app reGuard (compile c)) (quote t) =
      app (app (natCode.val (c.eval (encodeTerm t))) idB) ⊥ := by
    have : app (app reGuard (compile c)) (quote t) =
        app (app (app (compile c) (app encP (quote t))) idB) ⊥ := by
      unfold reGuard; beta
    rw [this, encP_quote, compile_spec]
  rw [happ, hc]
  constructor
  · intro hW
    have hm : (0 : ℕ) ∈ (Part.assert (∃ u, encodeTerm u = encodeTerm t ∧ W u)
        fun _ => Part.some ()).map fun _ => 0 :=
      (Part.mem_map_iff _).mpr ⟨(), Part.mem_assert_iff.mpr ⟨⟨t, rfl, hW⟩, Part.mem_some ()⟩, rfl⟩
    rw [natCode.val_of_mem hm]
    exact kB_apply _ _
  · intro hW
    have hnd : ¬ ((Part.assert (∃ u, encodeTerm u = encodeTerm t ∧ W u)
        fun _ => Part.some ()).map fun _ => (0 : ℕ)).Dom := by
      intro hdom
      obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp hdom
      obtain ⟨u, hu, _⟩ := (Part.mem_map_iff _).mp hv
      obtain ⟨u', hs, hWs⟩ := (Part.mem_assert_iff.mp hu).1
      exact hW (Hstar.PartrecCompiler.encodeTerm_injective hs ▸ hWs)
    rw [natCode.val_of_not_dom hnd, bot_apply, bot_apply]

/-- If the codes below `d` are r.e., then `d` has a closed SKJ realizer. -/
theorem re_definable {σ : Ty} {d : σ.dom}
    (h : REPred fun n => ∃ t, encodeTerm t = n ∧ CodesBelow σ d t) :
    ∃ t : Term, Realizes σ d (Algebra.denote t) :=
  definable_iff_computable.mpr (semidecides_of_re h)

end Hstar.PlotkinFlat
