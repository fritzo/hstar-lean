module

public import Hstar.Oracle.ZeroCut
import Hstar.Oracle.ClassifierClosure
import Hstar.Oracle.Transfer
import Hstar.Oracle.Certificates
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.Callback
public import Hstar.Oracle.BoundPairs

/-! # Extensional callbacks on paired zero sets

Even given the strongest failure test, a callback whose output depends
only on numerical zeros reverses inclusion of those zeros.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Cut
open TopChain
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "C" => embed (Algebra.denote Term.c)

def act (f x : Completion) := app (app f (annihilator x)) x

theorem boundPairs_range (f : Completion) (g : (ℕ → Prop) → Completion)
    (hg : ∀ x, act f x = g (reads x)) :
    app (embed (Algebra.denote boundPairs)) f = ⨆ p, g p := by
  rw [boundPairs_apply]
  change (⨆ x, act f x) = _
  simp only [hg]
  refine le_antisymm (iSup_le fun x => le_iSup g (reads x)) (iSup_le fun p => ?_)
  have he : reads (name p) = p := funext fun n => propext (reads_name p n)
  exact le_iSup_of_le (name p) (congrArg g he).ge

private def tailTest (i : ℕ) := annihilator (embed (chain i))

private theorem tail_ne (i : ℕ) : tailTest i ≠ BOT := by
  intro h
  have ha : app (tailTest i) TOP = BOT := by rw [h, bot_apply]
  exact chain_ne_top i (le_antisymm _root_.le_top
    ((embed_le_iff _ _).mp (annihilator_apply_eq_bot.mp ha)))

private theorem tail_limit {x : Completion} (hx : ∀ i, x ≤ tailTest i) : x = BOT := by
  apply le_antisymm _ (embed_bot_le _)
  apply bot_of_top
  rw [← iSup_embed_chain]
  refine app_chain x _ (fun _ _ h => (embed_le_iff _ _).mpr (monotone_chain h)) _ ?_
  exact fun n => (le_annihilator_iff.mp (hx n)).le

private def grow (p q : ℕ → Prop) (i : ℕ) : Completion :=
  name p ⊔ app (app C (tableOf DiscreteTestable.nat (fun n => ¬ q n))) (tailTest i)

private theorem grow_anti (p q : ℕ → Prop) : Antitone (grow p q) := by
  intro i j h
  exact sup_le_sup le_rfl (app_mono le_rfl (annihilator_le_iff.mpr
    ((embed_le_iff _ _).mpr (monotone_chain h))))

private theorem grow_at {p q : ℕ → Prop} {n : ℕ} (hp : p n) (i : ℕ) :
    app (grow p q i) (numeral n) = @ite _ (q n) (Classical.propDecidable _) BOT (tailTest i) := by
  have he := (classifies_domStates DiscreteTestable.nat (fun m => ¬ q m)).encode n
  change app (tableOf _ _) (embed (TestingLogic.Testable.numeral n)) = _ at he
  rw [Reach.numeral_eq] at he
  have hz := (reads_name p n).mpr hp
  unfold reads numeral at hz
  rw [grow, sup_app, tran_apply, numeral, he, hz, sup_eq_right.mpr (embed_bot_le _)]
  by_cases h : q n
  · rw [ite_eq_right (not_not.mpr h), ite_eq_left h, bot_apply]
  · rw [ite_eq_left h, ite_eq_right h, identity_apply]

private theorem grow_reads {p q : ℕ → Prop} (h : ∀ n, q n → p n) (i : ℕ) :
    reads (grow p q i) = q := by
  funext n
  apply propext
  constructor
  · intro hz
    have hp := (reads_name p n).mp (le_antisymm
      ((app_mono (show name p ≤ grow p q i from le_sup_left) le_rfl).trans_eq hz)
      (embed_bot_le _))
    by_contra hn
    unfold reads at hz
    rw [grow_at hp, ite_eq_right hn] at hz
    exact tail_ne i hz
  · intro hn
    unfold reads
    rw [grow_at (h n hn), ite_eq_left hn]

private theorem grow_limit (p q : ℕ → Prop) :
    annihilator (name p) ≤ ⨆ i, annihilator (grow p q i) := by
  apply le_of_app_le
  intro y
  rw [iSup_app_left]
  by_cases h : ∀ i, y ≤ grow p q i
  · have hy : y ≤ name p := by
      apply (name_le _ _).mpr
      intro n hp
      apply tail_limit
      intro i
      refine (app_mono (h i) le_rfl).trans ?_
      rw [grow_at hp]
      split
      · exact embed_bot_le _
      · exact le_rfl
    rw [annihilator_apply_of_le hy]
    exact embed_bot_le _
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact (le_embed_top _).trans (le_iSup_of_le i (annihilator_apply_of_not_le hi).ge)

/-- A uniform upper bound over a smaller zero set persists on larger ones. -/
theorem paired_limit {p q : ℕ → Prop} (h : ∀ n, q n → p n) (f z : Completion)
    (hz : ∀ x, reads x = q → act f x ≤ z) : act f (name p) ≤ z := by
  let k := fun i => annihilator (grow p q i)
  have hk : Monotone k := fun _ _ hij => annihilator_le_iff.mpr (grow_anti p q hij)
  let obs := app (app C f) (name p)
  have he (x) : app obs x = app (app f x) (name p) := tran_apply _ _ _
  unfold act
  rw [← he]
  refine (app_mono le_rfl (grow_limit p q)).trans (app_chain obs k hk z ?_)
  intro i
  rw [he]
  exact (app_mono le_rfl le_sup_left).trans (hz _ (grow_reads h i))

theorem paired_antitone (f : Completion) (g : (ℕ → Prop) → Completion)
    (hg : ∀ x, act f x = g (reads x)) : Antitone g := by
  intro q p h
  have e : reads (name p) = p := funext fun n => propext (reads_name p n)
  have hh := paired_limit h f (g q) (fun x hx => by rw [hg, hx])
  rwa [hg, e] at hh

theorem paired_collapse (f : Completion) (g : (ℕ → Prop) → Completion)
    (hg : ∀ x, act f x = g (reads x)) :
    app (embed (Algebra.denote boundPairs)) f = g (fun _ => False) := by
  rw [boundPairs_range f g hg]
  exact le_antisymm (iSup_le fun _ => paired_antitone f g hg (fun _ h => h.elim)) (le_iSup _ _)

/-- Even the zero verdict alone cannot uniformly implement negative membership. -/
theorem no_paired_negation (n : ℕ) :
    ¬ ∃ f, ∀ x, act f x = BOT ↔ ¬ reads x n := by
  rintro ⟨f,h⟩
  have he := paired_limit (p := fun _ => True) (q := fun _ => False)
    (fun _ _ => trivial) f BOT (fun x hx => ((h x).mpr (by rw [hx]; exact id)).le)
  exact (h _).mp (le_antisymm he (embed_bot_le _)) ((reads_name _ _).mpr trivial)

end Hstar.Observation.Completion.Cut
