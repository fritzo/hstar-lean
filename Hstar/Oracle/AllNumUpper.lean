module

public import Hstar.Oracle.AllNum
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.ConvergenceUndecidable
public import Hstar.Oracle.EffectiveTree
import Hstar.Oracle.Profile

/-! # Upper bound for recursive universal tests -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion.AllNum

open Hstar.ClosedLambda Hstar.EffectiveHierarchy Hstar.QLess Hstar.PartrecCompiler
open Hstar.PlotkinFlat (quote)
open Hstar.Quoting (CODE denote_quoteTerm)
open Hstar.Plotkin (idB)
open Profile Arithmetical

local notation "I" => embed idB

private def builder (a : Behavior) := lam2 (cst Behavior.rawSemi ⋆
  (cst PlotkinFlat.eqC ⋆ v1 ⋆ (cst CODE ⋆ v0) ⋆ cst a))

private theorem build (a : Behavior) (t : Term) :
    Behavior.app (builder a) (quote t) = entry t a := by
  apply le_antisymm <;> apply Behavior.le_of_app_le <;> intro b <;> rw [entry_apply] <;>
    unfold builder <;> simp only [lam2_apply, Algebra.eval, eval_cst, Fin.cases_zero] <;> exact le_rfl

private theorem entry_arith (a : Behavior) :
    Arithmetical fun r m => embed (entry (decodeSyntax m) a) ≤ realize (asSet r) := by
  obtain ⟨k, hk⟩ := onto (builder a)
  apply (fits_arith (primrec_appIndex.comp (Primrec.const k) primrec_quoteIndex)).congr
  intro r m
  rw [fits_iff, val_app, hk, quoteIndex, val_encode, denote_quoteTerm, build]

private def idx (p : ℕ × ℕ) :=
  appIndex (appIndex (encodeTerm .c) p.1) (encodeTerm (numTerm p.2))

private theorem idx_prim : Primrec idx :=
  primrec_appIndex.comp (primrec_appIndex.comp (Primrec.const _) Primrec.fst)
    (primrec_encodeNum.comp Primrec.snd)

private theorem row_iff (R : Set ℕ) (m n : ℕ) (a : List ℕ) :
    sees R (idx (m,n)) a ↔ stack a ∈ (row (realize R) (decodeSyntax m) n).carrier := by
  rw [sees_iff, idx, val_app, val_app, val_encode, val_encode, denote_numTerm,
    ← app_embed, ← app_embed, tran_apply]
  rfl

private theorem upper (x y : Completion) :
    x ≤ y ↔ ∀ a, stack a ∈ x.carrier → stack a ∈ y.carrier := by
  refine ⟨fun h _ ha => h ha, fun h => ?_⟩
  exact (iSup_embed_below x).ge.trans (iSup_le fun b => (below_iff _ _).mpr fun a ha =>
    h a (b.property ha))

private theorem safe_arith :
    Arithmetical fun r m => safe (realize (asSet r)) (decodeSyntax m) := by
  obtain ⟨i, hi⟩ := onto idB
  apply ((sees_arith (idx_prim.comp Primrec.fst) Primrec.snd).imp
    (hit_arith (Primrec.const i) Primrec.snd)).all.all.congr
  intro r m
  simp only [safe, row_iff, hit_iff, hi, upper, mem_embed]

private theorem pass_arith :
    Arithmetical fun r m => passes (realize (asSet r)) (decodeSyntax m) := by
  obtain ⟨i, hi⟩ := onto idB
  apply ((hit_arith (Primrec.const i) Primrec.snd).imp
    (sees_arith (idx_prim.comp Primrec.fst) Primrec.snd)).all.all.congr
  intro r m
  simp only [passes, row_iff, hit_iff, hi, upper, mem_embed]

private theorem pre_arith :
    Arithmetical fun r (_ : ℕ) => step (realize (asSet r)) ≤ realize (asSet r) := by
  have h : Arithmetical fun r m =>
      embed (entry (decodeSyntax m) (answer (realize (asSet r)) (decodeSyntax m))) ≤
        realize (asSet r) := by
    apply ((safe_arith.imp ((pass_arith.imp (entry_arith idB)).conj
      (pass_arith.neg.imp (entry_arith ⊥)))).conj
        (safe_arith.neg.imp (entry_arith Top.top))).congr
    intro r m
    unfold answer
    split_ifs <;> simp_all
  apply (h.comp (Primrec.snd (α := ℕ))).all.congr
  intro r _
  change _ ↔ (⨆ t, embed (entry t (answer (realize (asSet r)) t))) ≤ _
  rw [iSup_le_iff]
  refine ⟨fun hh t => ?_, fun hh m => hh (decodeSyntax m)⟩
  simpa only [decode_encodeSyntax] using hh (encodeTerm t)

theorem coanalytic {m : ℕ → Term}
    (hm : Primrec fun n => encodeTerm (m n)) {a : ℕ → List Term}
    (ha : Primrec fun n => (a n).map encodeTerm) :
    Coanalytic fun n => (a n).map Code.ofTerm ∈
      (app (embed (Algebra.denote (m n))) oracle).carrier := by
  apply ((pre_arith.imp (sees_arith hm ha)).allSequences).congr
  intro n
  refine (forall_asSet_iff (p := fun R => step (realize R) ≤ realize R →
    sees R (encodeTerm (m n)) ((a n).map encodeTerm))).trans ?_
  simp only [sees_iff, stack, List.map_map, Function.comp_def, decode_encodeSyntax, val_encode]
  constructor
  · intro h
    obtain ⟨R, hr⟩ := realize_onto oracle
    specialize h R
    rw [hr] at h
    exact h step.map_lfp.le
  · exact fun h _ hr => app_mono le_rfl (step.lfp_le hr) h

end Hstar.Observation.Completion.AllNum
