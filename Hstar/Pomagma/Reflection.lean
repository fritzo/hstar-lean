module

public import Hstar.Pomagma.CompletedAnnihilator
import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedInduction
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Order reflection through the graph of evaluation

A claim pairs a code for its upper bound with its proposed lower bound.
The graph of evaluation is the join of all tight claims. A single
inequality against this graph covers all outputs of a proof checker.
-/

@[expose] public noncomputable section

namespace Hstar.Pomagma.Reflection

open Hstar.Observation
open Completion (embed app pair comp)
open Hstar.Pomagma.CompletedHybridCodes

local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "PAIR" => embed (Algebra.denote Term.pair)
local notation "S" => embed (Algebra.denote Term.s)

/-- A Church pair passes both fields to the same continuation. -/
private theorem consume_pair (b x k : Completion) :
    app (pair b x) k = app (app k b) x := by
  unfold pair
  approximate_completion
  exact Algebra.pair_apply (D := Behavior) _ _ _

/-- Any family of distinguishable keys supports exact retrieval, including
when several keys have identical denotations. -/
theorem row_le_iff {ι : Type} (key : ι → Completion) (value : ι → Completion)
    (i : ι) (x probe : Completion) (hit : app probe (key i) = I)
    (miss : ∀ j, i ≠ j → app probe (key j) = BOT) :
    pair (key i) x ≤ (⨆ j, pair (key j) (value j)) ↔ x ≤ value i := by
  constructor
  · intro h
    have obs := Completion.app_mono h (le_refl probe)
    rw [consume_pair, hit, Completion.identity_apply, Completion.iSup_app_left] at obs
    refine obs.trans (iSup_le fun j => ?_)
    rw [consume_pair]
    by_cases he : i = j
    · subst j
      rw [hit, Completion.identity_apply]
    rw [miss j he, Completion.bot_apply]
    exact Completion.embed_bot_le _
  intro h
  exact le_iSup_of_le i (Completion.app_mono le_rfl h)

/-- The graph is a pure term built from the enumerator, pairing and evaluation. -/
def graph (enumerate eval : Behavior) : Behavior :=
  Behavior.app enumerate (Behavior.app (Behavior.app (Algebra.denote .s)
    (Algebra.denote .pair)) eval)

open PlotkinFlat in
theorem free_graph :
    embed (graph each Quoting.EVAL) =
      ⨆ t : Term, pair (embed (quote t)) (embed (Algebra.denote t)) := by
  unfold graph
  rw [embed_each]
  apply iSup_congr
  intro t
  rw [← Completion.app_embed, ← Completion.app_embed, ← Completion.app_embed,
    Completion.subs_apply, Completion.app_embed Quoting.EVAL, Quoting.EVAL_quote]
  rfl

open PlotkinFlat in
theorem free_row_iff (b : Term) (x : Completion) :
    pair (embed (quote b)) x ≤ embed (graph each Quoting.EVAL) ↔
      x ≤ embed (Algebra.denote b) := by
  rw [free_graph]
  apply row_le_iff (fun t => embed (quote t)) (fun t => embed (Algebra.denote t))
    b x (embed (Behavior.app eqC (quote b)))
  · rw [Completion.app_embed, eq_quote, ite_eq_left rfl]
  intro t ht
  rw [Completion.app_embed, eq_quote, ite_eq_right ht]

/-- A checker accepts a proof by emitting a row, and rejects by returning
BOT. This theorem also gives the exact condition on all other outputs. -/
theorem sound_iff (check : Behavior) :
    Behavior.app PlotkinFlat.each check ≤ graph PlotkinFlat.each Quoting.EVAL ↔
      ∀ p : Term, embed (Behavior.app check (PlotkinFlat.quote p)) ≤
        embed (graph PlotkinFlat.each Quoting.EVAL) := by
  rw [← Completion.embed_le_iff, PlotkinFlat.embed_each, iSup_le_iff]

/-- Applying a soundness bound needs only the successful check of one proof. -/
theorem reflect_claim {check : Behavior} {p b : Term} {x : Completion}
    (sound : Behavior.app PlotkinFlat.each check ≤ graph PlotkinFlat.each Quoting.EVAL)
    (accepted : pair (embed (PlotkinFlat.quote b)) x ≤
      embed (Behavior.app check (PlotkinFlat.quote p))) :
    x ≤ embed (Algebra.denote b) :=
  (free_row_iff _ _).mp (accepted.trans ((sound_iff _).mp sound p))

/-- The same graph works on canonical structural codes. -/
theorem hybrid_graph (f : Completion) :
    app (embed ENUMCODE) (app (app S PAIR) f) =
      ⨆ t : HuffmanCode.CodeTerm codeShape, pair (embed t.code) (app f (embed t.code)) := by
  apply le_antisymm
  · rw [enumcode_le_iff]
    intro t
    rw [Completion.subs_apply]
    exact le_iSup_of_le t le_rfl
  apply iSup_le
  intro t
  have h := (enumcode_le_iff (app (app S PAIR) f) _).mp le_rfl t
  rw [Completion.subs_apply] at h
  exact h

theorem hybrid_row_iff {b : Completion} (hb : IsCode b) (x f : Completion) :
    pair b x ≤ app (embed ENUMCODE) (app (app S PAIR) f) ↔ x ≤ app f b := by
  obtain ⟨t, ht⟩ := CompletedHuffmanGame.canonical_of_fixed_valid codeShapeL codeShapeR hb.1 hb.2
  let t' : HuffmanCode.CodeTerm codeShape := t
  have he : b = embed t'.code := ht
  rw [he, hybrid_graph]
  apply row_le_iff (fun u : HuffmanCode.CodeTerm codeShape => embed u.code)
    (fun u => app f (embed u.code)) t' x
    (embed (Behavior.app (HuffmanCode.eqCode codeShape) t'.code))
  · rw [Completion.app_embed, HuffmanCode.eq_code, ite_eq_left rfl]
  intro u hu
  rw [Completion.app_embed, HuffmanCode.eq_code, ite_eq_right hu]

theorem check_le_enum {p : Completion} (hp : IsCode p) (f : Completion) :
    app f p ≤ app (embed ENUMCODE) f := by
  obtain ⟨t, ht⟩ := CompletedHuffmanGame.canonical_of_fixed_valid codeShapeL codeShapeR hp.1 hp.2
  rw [ht]
  exact (enumcode_le_iff f _).mp le_rfl t

theorem reflect_eval {b x : Completion} (hb : IsCode b)
    (h : app (app PAIR b) x ≤ app (embed ENUMCODE) (app (app S PAIR) (embed EVAL))) :
    x ≤ app (embed EVAL) b :=
  (hybrid_row_iff hb _ _).mp h

theorem eval_row {b : Completion} (hb : IsCode b) :
    app (app PAIR b) (app (embed EVAL) b) ≤ app (embed ENUMCODE) (app (app S PAIR) (embed EVAL)) :=
  (hybrid_row_iff hb _ _).mpr le_rfl

/-- A sound checker can discharge individual claims without listing other proofs. -/
theorem hybrid_reflect_claim {p b x check : Completion} (hp : IsCode p) (hb : IsCode b)
    (sound : app (embed ENUMCODE) check ≤ app (embed ENUMCODE) (app (app S PAIR) (embed EVAL)))
    (accepted : pair b x ≤ app check p) : x ≤ app (embed EVAL) b :=
  reflect_eval hb (accepted.trans ((check_le_enum hp check).trans sound))

open CompletedAnnihilator

local notation "G" => app (embed ENUMCODE) (app (app S PAIR) (embed EVAL))

/-- The quoted annihilator tests all tight rows simultaneously. -/
theorem graph_qann : app G QANN = BOT := by
  rw [hybrid_graph, Completion.iSup_app_left]
  apply le_antisymm _ (Completion.embed_bot_le _)
  apply iSup_le
  intro t
  rw [consume_pair]
  apply le_of_eq
  apply qann_eval
  constructor
  · rw [Completion.app_embed]
    exact congrArg embed (CompletedHuffmanGame.cast_code codeShapeL codeShapeR t)
  rw [Completion.app_embed]
  exact congrArg embed (CompletedHuffmanGame.testcode_val_pure codeShapeL codeShapeR t)

/-- On a join of canonical claims, absence of failures and inclusion in
the evaluation graph express exactly the same reflection principle. -/
theorem claims_iff {ι : Type} (b x : ι → Completion) (hb : ∀ i, IsCode (b i)) :
    (⨆ i, pair (b i) (x i)) ≤ G ↔ app (⨆ i, pair (b i) (x i)) QANN = BOT := by
  constructor
  · intro h
    exact le_antisymm ((Completion.app_mono h le_rfl).trans_eq graph_qann)
      (Completion.embed_bot_le _)
  intro h
  apply iSup_le
  intro i
  apply (hybrid_row_iff (hb i) _ _).mpr
  have hi := Completion.app_mono (le_iSup (fun j => pair (b j) (x j)) i) (le_refl QANN)
  rw [h, consume_pair, qann_eq (hb i)] at hi
  exact Completion.annihilator_apply_eq_bot.mp (le_antisymm hi (Completion.embed_bot_le _))

/-- A proof generator may keep private state. Simulating one step on its
observable claims suffices to transfer an invariant to the entire output. -/
theorem local_sound {out gen step g : Completion}
    (base : app out BOT ≤ g) (sim : comp out gen ≤ comp step out)
    (inv : app step g ≤ g) :
    app out (app (embed (Algebra.denote Term.leastFixedPoint)) gen) ≤ g := by
  apply Completion.app_Y_le
  intro n
  induction n with
  | zero => exact base
  | succ n ih =>
    have h := Completion.app_mono sim (le_refl (Completion.iter gen n))
    rw [Completion.comp_apply, Completion.comp_apply] at h
    exact h.trans ((Completion.app_mono le_rfl ih).trans inv)

end Hstar.Pomagma.Reflection
