module

public import Hstar.Oracle.PairedLimits
import Hstar.Oracle.Callback
import Hstar.Oracle.Certificates
import Hstar.Oracle.ClassifierClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedInduction

/-! # Canonicalization is a discontinuous closure -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Cut
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "R" => embed (Algebra.denote Term.inr)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "C" => embed (Algebra.denote Term.c)

def normalize (x : Completion) := name (reads x)

theorem reads_normalize (x : Completion) : reads (normalize x) = reads x :=
  funext fun _ => propext (reads_name _ _)

theorem name_anti : Antitone name := fun _ _ h =>
  (name_le _ _).mpr (fun n hn => (reads_name _ _).mpr (h n hn))

theorem normalize_mono : Monotone normalize := by
  intro x y h
  exact name_anti (show reads y ≤ reads x from fun _ hy =>
    le_antisymm ((app_mono h le_rfl).trans_eq hy) (embed_bot_le _))

theorem normalize_extensive (x : Completion) : x ≤ normalize x :=
  (name_le _ _).mpr fun _ h => h

theorem normalize_idem (x : Completion) : normalize (normalize x) = normalize x := by
  rw [normalize, reads_normalize]
  rfl

/-- On canonical pairs, evaluating the failure test on a singleton implements
the opposite polarity of a membership query. -/
theorem canonical_dual (p : ℕ → Prop) (n : ℕ) :
    app (annihilator (name p)) (embed (Behavior.app PartrecCompiler.eqC
      (PartrecCompiler.num n))) = BOT ↔ ¬ p n := by
  rw [annihilator_apply_eq_bot, name_le]
  simp only [reads, numeral, app_embed, PartrecCompiler.eq_num]
  constructor
  · intro h hn
    have e := h n hn
    rw [ite_eq_left rfl] at e
    exact Plotkin.idB_ne_bot (embedding.injective e)
  · intro hn m hm
    rw [ite_eq_right (show n ≠ m from fun h => hn (h.symm ▸ hm))]

private theorem infinity (i : ℕ) : app (name (fun n => i ≤ n)) (app Y R) = BOT := by
  have e (k : ℕ) : iter R k ≤ numeral (i+k) := by
    induction k with
    | zero => exact embed_bot_le _
    | succ k ih =>
      rw [iter, Nat.add_succ]
      exact (app_mono le_rfl ih).trans_eq (app_embed _ _)
  apply le_antisymm _ (embed_bot_le _)
  exact app_Y_le fun k => (app_mono le_rfl (e k)).trans_eq
    ((reads_name _ _).mpr (Nat.le_add_right _ _))

/-- The decreasing tails have empty intersection but all constrain the
infinite successor chain. Thus no program can perform this normalization. -/
theorem no_normalizer : ¬ ∃ f, ∀ x, app f x = normalize x := by
  rintro ⟨f,h⟩
  let x := fun i : ℕ => name (fun n => i ≤ n)
  have hx : Monotone x := fun _ _ h => name_anti (fun _ hn => h.trans hn)
  have hz : reads (⨆ i, x i) = (fun _ => False) := by
    funext n
    apply propext
    refine iff_false_intro fun he => Nat.not_succ_le_self n ?_
    exact (reads_name (fun m => n+1 ≤ m) n).mp
      (le_antisymm ((app_mono (le_iSup x (n+1)) le_rfl).trans_eq he) (embed_bot_le _))
  have ha : app f (⨆ i, x i) ≤ ⨆ i, x i := by
    apply app_chain f x hx
    intro i
    rw [h]
    have he : normalize (x i) = x i :=
      congrArg name (show reads (x i) = _ from funext fun n => propext (reads_name _ n))
    rw [he]
    exact le_iSup x i
  rw [h, normalize, hz] at ha
  have ht := ((name_le (fun _ => False) TOP).mpr (fun _ he => he.elim)).trans ha
  have he := app_mono ht (le_refl (app Y R))
  rw [top_apply, iSup_app_left] at he
  exact Behavior.bot_ne_top (embedding.injective (le_antisymm (embed_bot_le TOP)
    (he.trans (iSup_le fun i => (infinity i).le))))

private def prefixName (i : ℕ) := name (fun n => n < i)

private theorem neg_limit :
    annihilator (name (fun _ => True)) ≤ ⨆ i, annihilator (prefixName i) := by
  apply le_of_app_le
  intro y
  rw [iSup_app_left]
  by_cases h : ∀ i, y ≤ prefixName i
  · have hy := (name_le (fun _ => True) y).mpr fun n _ =>
      (name_le _ _).mp (h (n+1)) n (Nat.lt_succ_self n)
    rw [annihilator_apply_of_le hy]
    exact embed_bot_le _
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact (le_embed_top _).trans (le_iSup_of_le i (annihilator_apply_of_not_le hi).ge)

/-- Even with canonical pairs, no callback emits a nonzero result exactly
when the input includes every number. -/
theorem no_canonical_totality :
    ¬ ∃ f, ∀ p, act f (name p) ≠ BOT ↔ ∀ n, p n := by
  rintro ⟨f,h⟩
  let k := fun i => annihilator (prefixName i)
  have hm : Monotone k := fun _ _ hij =>
    annihilator_le_iff.mpr (name_anti (fun _ hn => lt_of_lt_of_le hn hij))
  let w := name (fun _ => True)
  let t := app (app C f) w
  have ht (x) : app t x = app (app f x) w := tran_apply _ _ _
  apply (h (fun _ => True)).mpr (fun _ => trivial)
  refine le_antisymm ?_ (embed_bot_le _)
  change app (app f _) w ≤ _
  rw [← ht]
  refine (app_mono le_rfl neg_limit).trans (app_chain t k hm BOT ?_)
  intro i
  have hi : act f (prefixName i) = BOT := by
    by_contra e
    exact Nat.lt_irrefl i ((h _).mp e i)
  rw [ht]
  exact (app_mono le_rfl (show w ≤ prefixName i from name_anti (fun _ _ => trivial))).trans_eq hi

end Hstar.Observation.Completion.Cut
