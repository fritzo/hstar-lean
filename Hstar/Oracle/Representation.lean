module

import Hstar.Oracle.AllNumUpper
public import Hstar.Oracle.Sketch
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Archive.PlotkinRE
public import Hstar.Oracle.AllNum
public import Hstar.Oracle.BindStrength
import Hstar.Oracle.AllNumLower

/-! # Relative definability of entire completed values -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion

open Hstar.ClosedLambda Hstar.EffectiveHierarchy Hstar.QLess Hstar.PartrecCompiler
open Hstar.Quoting (EVAL EVAL_quote)
open Hstar.PlotkinFlat (decP decP_num)
open Profile Arithmetical

local notation "ap" => Behavior.app
local notation "BOT" => embed (⊥ : Behavior)

def Diagram (x : Completion) := Coanalytic fun n => embed (val n) ≤ x

def Relative (o x : Completion) := ∃ b : Behavior, app (embed b) o = x

theorem Relative.refl (o : Completion) : Relative o o :=
  ⟨_, identity_apply _⟩

theorem Relative.trans {o x y : Completion} (hx : Relative o x) (hy : Relative x y) :
    Relative o y := by
  obtain ⟨f, rfl⟩ := hx
  obtain ⟨g, rfl⟩ := hy
  refine ⟨Algebra.comp g f, ?_⟩
  approximate_completion
  exact Behavior.comp_apply _ _ _

private theorem diagram_of_least {o : Completion} {p : Completion → Prop}
    (hp : Arithmetical fun r (_ : ℕ) => p (realize (asSet r)))
    (ho : p o) (hl : ∀ x, p x → o ≤ x) {x : Completion} (hx : Relative o x) : Diagram x := by
  obtain ⟨b, rfl⟩ := hx
  obtain ⟨i, rfl⟩ := onto b
  have h : Arithmetical fun r n => embed (val n) ≤ app (embed (val i)) (realize (asSet r)) := by
    apply ((hit_arith Primrec.fst Primrec.snd).imp (sees_arith (Primrec.const i) Primrec.snd)).all.congr
    intro r n
    simp only [hit_iff, sees_iff, below_iff]
  apply (hp.imp h).allSequences.congr
  intro n
  refine (forall_asSet_iff (p := fun R => p (realize R) →
    embed (val n) ≤ app (embed (val i)) (realize R))).trans ?_
  constructor
  · intro hh
    obtain ⟨R, he⟩ := realize_onto o
    specialize hh R
    rw [he] at hh
    exact hh ho
  · exact fun hh _ hr => hh.trans (app_mono le_rfl (hl _ hr))

theorem diagram_covariant (f g : Behavior) {x : Completion}
    (h : Relative (covariantSup (embed f) (embed g)) x) : Diagram x := by
  obtain ⟨i, rfl⟩ := onto f
  obtain ⟨j, rfl⟩ := onto g
  refine diagram_of_least (p := fun z => ∀ y,
    app (embed (val i)) y ≤ app (embed (val j)) z → y ≤ z)
    ((closed_arith i j).congr fun _ _ => closed_iff _ _ _) (fun _ => covariantSup_closed)
    (fun _ hz => sInf_le hz) h

private def emit (a : Behavior) := lam2 ((v1 ⋆ (cst a ⋆ v0)) ⋆ (cst EVAL ⋆ (cst decP ⋆ v0)))

private def generate (a : Behavior) := lam1 (cst Trees.rows ⋆ (cst (emit a) ⋆ v0))

private theorem generate_apply (a : Behavior) (o : Completion) :
    app (embed (generate a)) o = ⨆ n, app (app o (embed (ap a (num n)))) (embed (val n)) := by
  have hg : app (embed (generate a)) o = app (embed Trees.rows) (app (embed (emit a)) o) := by
    approximate_completion
    unfold generate
    beta
  have hr (x : Completion) : app (embed Trees.rows) x = ⨆ n, app x (embed (num n)) := by
    apply le_antisymm
    · rw [app_right]
      exact iSup_le fun b => (Trees.embed_rows_le _ _).mpr fun i =>
        le_iSup_of_le i (embed_app_le b.property le_rfl)
    · refine iSup_le fun i => ?_
      rw [app_left]
      exact iSup_le fun b => (Trees.embed_rows_le b.val _).mp (embed_app_le le_rfl b.property) i
  rw [hg, hr]
  apply iSup_congr
  intro n
  have hd : ap EVAL (ap decP (num n)) = val n := by
    obtain ⟨t, rfl⟩ := encodeTerm_surjective n
    rw [decP_num, EVAL_quote, val_encode]
  rw [← hd]
  approximate_completion
  unfold emit
  beta

theorem Diagram.relative {o x : Completion} (h : Diagram x)
    (ho : ∀ p : ℕ → Prop, Coanalytic p → Answers o p) : Relative o x := by
  classical
  obtain ⟨a, ha⟩ := ho _ h
  refine ⟨generate a, ?_⟩
  rw [generate_apply]
  apply le_antisymm
  · refine iSup_le fun n => ?_
    rw [ha]
    split
    next hn => rw [identity_apply]; exact hn
    next => rw [bot_apply]; exact embed_bot_le _
  · refine (iSup_embed_below x).ge.trans (iSup_le fun b => ?_)
    obtain ⟨n, hn⟩ := onto b.val
    apply le_iSup_of_le n
    rw [ha, ite_eq_left (show embed (val n) ≤ x by rw [hn]; exact b.property), hn, identity_apply]

def Universal (o : Completion) := ∀ x, Relative o x ↔ Diagram x

theorem universal_allNum : Universal AllNum.oracle := by
  intro x
  exact ⟨diagram_of_least (p := fun z => AllNum.step z ≤ z) AllNum.pre_arith
    AllNum.step.map_lfp.le (fun _ => AllNum.step.lfp_le), fun h =>
    h.relative (fun _ => AllNum.answers)⟩

theorem universal_bind : ∃ r : Behavior, Universal (wellFoundedPart r) := by
  obtain ⟨r, _, ha, _⟩ := bind_complete
  refine ⟨r, fun x => ⟨?_, fun h => h.relative fun p => (ha p).mpr⟩⟩
  rw [wellFoundedPart, ← covariantSup_identity]
  exact diagram_covariant _ _

theorem Universal.to_sketch {o : Completion} (ho : Universal o) : Universal (sketch o) := by
  have up : Relative o (sketch o) := by
    refine ⟨Algebra.comp (Algebra.denote .closure) update, ?_⟩
    unfold Completion.sketch
    approximate_completion
    exact Behavior.comp_apply _ _ _
  have down : Relative (sketch o) o := by
    let read := lam2 (v1 ⋆ (cst (Algebra.denote .pair) ⋆ v0 ⋆ cst ⊥) ⋆ cst Behavior.falseSelector)
    refine ⟨read, ext_app fun c => ?_⟩
    rw [← sketch_read o c]
    generalize Completion.sketch o = f
    unfold pair
    approximate_completion
    unfold read
    beta
  intro x
  exact ⟨fun h => (ho x).mp (up.trans h), fun h => down.trans ((ho x).mpr h)⟩

end Hstar.Observation.Completion
