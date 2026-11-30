module

public import Hstar.Plotkin.Computable
public import Hstar.ConvergenceUndecidable
import Hstar.ConvergenceRE

/-!
# From recursively enumerable sets to SKJ

This is the only place the Plotkin development meets the natural numbers, because
Mathlib's computability is stated on them. A program converts codes to numerals,
so every r.e. set of codes is semidecided in SKJ. Conversely a second program
reads numerals back as codes, and convergence is r.e., so every SKJ-semidecidable
set is r.e. Plotkin's computable elements are therefore exactly the definable ones.
-/

@[expose] public noncomputable section

namespace Hstar.PlotkinFlat

open Observation Observation.Behavior
open Hstar.Plotkin (idB id_app)
open Hstar.ClosedLambda
open scoped Hstar.ClosedLambda
open Hstar.PartrecCompiler (num natCode encodeTerm compile compile_spec pairC pair_num strictSucc
  strictSucc_num numTerm denote_numTerm primrec_encodeNum convergence_re ConvergesCode
  encodeTerm_injective encodeTerm_surjective leftC rightC left_num right_num num_zero
  num_succ_apply)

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

/-! ## From SKJ back to r.e. sets -/

/-- `\r m. qApp (r (left m)) (r (right m))`. -/
def dec3 : Behavior := lam2 (cst qApp ⋆ (v1 ⋆ (cst leftC ⋆ v0)) ⋆ (v1 ⋆ (cst rightC ⋆ v0)))
def dec2 : Behavior := lam2 (v0 ⋆ cst qJ ⋆ (cst dec3 ⋆ v1))
def dec1 : Behavior := lam2 (v0 ⋆ cst qK ⋆ (cst dec2 ⋆ v1))
def decStep : Behavior := lam2 (v0 ⋆ cst qS ⋆ (cst dec1 ⋆ v1))

/-- Reads the numeral of `encodeTerm t` back as the code of `t`. -/
def decP : Behavior := fixed decStep

theorem decP_num (t : Term) : app decP (num (encodeTerm t)) = quote t := by
  have hu (n : Behavior) : app decP n = app (app n qS) (app dec1 decP) := by
    rw [decP, fixed_app]
    unfold decStep; beta
  have h1 (r m : Behavior) : app (app dec1 r) m = app (app m qK) (app dec2 r) := by
    unfold dec1; beta
  have h2 (r m : Behavior) : app (app dec2 r) m = app (app m qJ) (app dec3 r) := by
    unfold dec2; beta
  have h3 (r m : Behavior) : app (app dec3 r) m =
      app (app qApp (app r (app leftC m))) (app r (app rightC m)) := by
    unfold dec3; beta
  induction t with
  | s => rw [hu]; exact kB_apply _ _
  | k =>
      rw [hu]
      change app (app (num (0 + 1)) _) _ = _
      rw [num_succ_apply, h1, num_zero, kB_apply]
      rfl
  | j =>
      rw [hu]
      change app (app (num (1 + 1)) _) _ = _
      rw [num_succ_apply, h1]
      change app (app (num (0 + 1)) _) _ = _
      rw [num_succ_apply, h2, num_zero, kB_apply]
      rfl
  | app x y ihx ihy =>
      rw [hu]
      change app (app (num (Nat.pair (encodeTerm x) (encodeTerm y) + 2 + 1)) _) _ = _
      rw [num_succ_apply, h1]
      change app (app (num (Nat.pair (encodeTerm x) (encodeTerm y) + 1 + 1)) _) _ = _
      rw [num_succ_apply, h2]
      change app (app (num (Nat.pair (encodeTerm x) (encodeTerm y) + 0 + 1)) _) _ = _
      rw [num_succ_apply, h3, left_num, right_num, Nat.unpair_pair]
      simp only [ihx, ihy]
      rfl

/-- Every set of codes semidecided in SKJ is r.e. -/
theorem re_of_semidecides {w : Behavior} {W : Term → Prop} (hw : Semidecides w W) :
    REPred fun n => ∃ t, encodeTerm t = n ∧ W t := by
  let U : Term := termOf (Algebra.comp w decP)
  let run : ℕ → Term := fun n => .app U (numTerm n)
  have hrun : Computable fun n => encodeTerm (run n) := by
    have : Primrec fun n : ℕ => Nat.pair (encodeTerm U) (encodeTerm (numTerm n)) + 3 :=
      Primrec.nat_add.comp (Primrec₂.natPair.comp (Primrec.const _) primrec_encodeNum)
        (Primrec.const 3)
    exact this.to_comp
  have hre : REPred fun n => ConvergesCode (encodeTerm (run n)) :=
    Partrec.comp convergence_re hrun
  refine hre.of_eq fun n => ?_
  obtain ⟨t, rfl⟩ := encodeTerm_surjective n
  have hval : (Algebra.denote (run (encodeTerm t)) : Behavior) = app w (quote t) := by
    change app (Algebra.denote U) (Algebra.denote (numTerm _)) = _
    rw [denote_termOf, denote_numTerm, Observation.Behavior.comp_apply, decP_num]
  have hconv : Converges (Code.ofTerm (run (encodeTerm t))) ↔ W t := by
    rw [converges_iff_ne_bot, ← denote_eq, hval]
    constructor
    · intro hne
      by_contra hW
      exact hne ((hw t).2 hW)
    · intro hW
      rw [(hw t).1 hW]
      exact Hstar.Plotkin.idB_ne_bot
  constructor
  · rintro ⟨u, hu, hc⟩
    rw [encodeTerm_injective hu] at hc
    exact ⟨t, rfl, hconv.mp hc⟩
  · rintro ⟨u, hu, hW⟩
    rw [encodeTerm_injective hu] at hW
    exact ⟨_, rfl, hconv.mpr hW⟩

/-- SKJ semidecides exactly the r.e. sets of codes. -/
theorem semidecidable_iff_re {W : Term → Prop} :
    (∃ w, Semidecides w W) ↔ REPred fun n => ∃ t, encodeTerm t = n ∧ W t :=
  ⟨fun ⟨_, hw⟩ => re_of_semidecides hw, semidecides_of_re⟩

/-- PL6: the elements of Plotkin's model with a closed SKJ realizer are exactly his
computable elements, those whose finite approximations form an r.e. set. -/
theorem definable_iff_re {σ : Ty} {d : σ.dom} :
    (∃ t : Term, Realizes σ d (Algebra.denote t)) ↔
      REPred fun n => ∃ t, encodeTerm t = n ∧ CodesBelow σ d t :=
  definable_iff_computable.trans semidecidable_iff_re

end Hstar.PlotkinFlat
