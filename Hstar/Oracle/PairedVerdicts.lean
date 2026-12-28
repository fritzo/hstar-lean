module

public import Hstar.Oracle.PairedLimits
import Hstar.Oracle.ClassifierClosure
import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.Certificates
import Hstar.ConjunctionBounds

/-! # Classification of zero verdicts on paired names -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Cut

open ClosedLambda
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "C" => embed (Algebra.denote Term.c)
local notation "J" => embed (Algebra.denote Term.j)

def Verdict (f : Completion) (v : (ℕ → Prop) → Prop) :=
  ∀ x, act f x = BOT ↔ v (reads x)

variable {f : Completion} {v : (ℕ → Prop) → Prop} {p q : ℕ → Prop}

theorem Verdict.upward (h : Verdict f v) (hp : v p) (he : ∀ n, p n → q n) : v q := by
  have hz := paired_limit he f BOT (fun x hx => ((h x).mpr (hx.symm ▸ hp)).le)
  have eq : reads (name q) = q := funext fun n => propext (reads_name _ _)
  exact eq ▸ (h _).mp (le_antisymm hz (embed_bot_le _))

private theorem strict_corner {g : Completion} (ha : app (app g BOT) TOP = BOT)
    (hb : app (app g TOP) BOT = BOT) : app (app g TOP) TOP = BOT := by
  have hs := bot_of_top ha.le
  suffices g ≤ BOT by
    rw [le_antisymm this (embed_bot_le _), bot_apply, bot_apply]
  refine (iSup_embed_below g).ge.trans (iSup_le fun b => ?_)
  by_cases e : b.val = ⊥
  · rw [e]
  have h0 := (embed_le_iff _ _).mp ((embed_app_le b.property (le_refl BOT)).trans hs)
  have ht := embed_app_le b.property (le_refl TOP)
  rw [Behavior.app_top_eq_top_of_strict_of_ne_bot b.val (le_bot_iff.mp h0) e] at ht
  have he := (app_mono ht (le_refl BOT)).trans_eq hb
  rw [top_apply] at he
  exact (le_embed_top _).trans he

private def mask (p : ℕ → Prop) :=
  app C (tableOf DiscreteTestable.nat (fun n => ¬ p n))

private theorem mask_at (p : ℕ → Prop) (t : Completion) (n : ℕ) :
    app (app (mask p) t) (numeral n) = @ite _ (p n) (Classical.propDecidable _) BOT t := by
  have h := (classifies_domStates DiscreteTestable.nat (fun m => ¬ p m)).encode n
  change app (tableOf _ _) (embed (TestingLogic.Testable.numeral n)) = _ at h
  rw [Reach.numeral_eq] at h
  rw [mask, tran_apply, numeral, h]
  by_cases hp : p n
  · rw [ite_eq_right (not_not.mpr hp), ite_eq_left hp, bot_apply]
  · rw [ite_eq_left hp, ite_eq_right hp, identity_apply]

private theorem mask_reads (p : ℕ → Prop) : reads (app (mask p) TOP) = p := by
  funext n
  apply propext
  rw [reads, mask_at]
  split
  · exact iff_of_true rfl (by assumption)
  · exact iff_of_false (fun e => Behavior.bot_ne_top (embedding.injective e.symm)) (by assumption)

private def mergeStep : Behavior :=
  lam5 (v4 ⋆ (cst (Algebra.denote .j) ⋆ (v3 ⋆ v1) ⋆ (v2 ⋆ v0)))

private theorem merge_beta (g a b x y : Completion) :
    app (app (app (app (app (embed mergeStep) g) a) b) x) y =
      app g (app a x ⊔ app b y) := by
  rw [← j_apply]
  approximate_completion
  unfold mergeStep
  beta

private theorem read_sup (a b : Completion) :
    reads (a ⊔ b) = fun n => reads a n ∧ reads b n := by
  funext n
  apply propext
  unfold reads
  rw [sup_app]
  exact ⟨fun h => ⟨le_antisymm (le_sup_left.trans_eq h) (embed_bot_le _),
    le_antisymm (le_sup_right.trans_eq h) (embed_bot_le _)⟩,
    fun h => by rw [h.1, h.2, sup_idem]⟩

private theorem mask_bot (p : ℕ → Prop) (n : ℕ) : reads (app (mask p) BOT) n := by
  rw [reads, mask_at, ite_self]

private theorem Verdict.weaken (h : Verdict f v) {x y : Completion}
    (he : x ≤ y) (hx : v (reads x)) : app (app f (annihilator y)) x = BOT :=
  le_antisymm ((app_mono (app_mono le_rfl (annihilator_le_iff.mpr he))
    le_rfl).trans_eq ((h x).mpr hx)) (embed_bot_le _)

theorem Verdict.inter (h : Verdict f v) (hp : v p) (hq : v q) : v (fun n => p n ∧ q n) := by
  let y := app (mask p) TOP ⊔ app (mask q) TOP
  have hy : reads y = fun n => p n ∧ q n := by unfold y; rw [read_sup, mask_reads, mask_reads]
  rw [← hy, ← h]
  unfold act
  unfold y
  rw [← merge_beta]
  apply strict_corner
  · rw [merge_beta]
    apply h.weaken (sup_le_sup (app_mono le_rfl (embed_bot_le _)) le_rfl)
    simp only [read_sup, mask_reads, mask_bot, true_and]
    exact hq
  · rw [merge_beta]
    apply h.weaken (sup_le_sup le_rfl (app_mono le_rfl (embed_bot_le _)))
    simp only [read_sup, mask_reads, mask_bot, and_true]
    exact hp

private theorem Verdict.limit (h : Verdict f v) (a : ℕ → ℕ → Prop)
    (ha : Antitone a) (hv : ∀ i, v (a i)) : v (fun n => ∀ i, a i n) := by
  let x := fun i => app (mask (a i)) TOP
  have hm : Monotone x := by
    intro i j hij
    refine app_mono (app_mono le_rfl ((tableOf_le_iff _ _ _).mpr ?_)) le_rfl
    exact fun n he hx => he (ha hij n hx)
  have e : reads (⨆ i, x i) = fun n => ∀ i, a i n := by
    funext n
    apply propext
    have he (i) : reads (x i) n ↔ a i n := by rw [show x i = _ from rfl, mask_reads]
    constructor
    · intro z i
      exact (he i).mp (le_antisymm ((app_mono (le_iSup x i) le_rfl).trans_eq z) (embed_bot_le _))
    · intro hh
      rw [reads, iSup_app_left]
      exact le_antisymm (iSup_le fun i => ((he i).mpr (hh i)).le) (embed_bot_le _)
  rw [← e, ← h]
  refine le_antisymm (app_chain _ x hm BOT ?_) (embed_bot_le _)
  intro i
  apply le_of_eq
  apply h.weaken (le_iSup x i)
  unfold x
  rw [mask_reads]
  exact hv i

def required (v : (ℕ → Prop) → Prop) (n : ℕ) := ∀ p, v p → p n

theorem Verdict.principal (h : Verdict f v) (hv : ∃ p, v p) :
    ∀ p, v p ↔ ∀ n, required v n → p n := by
  let a := fun i n : ℕ => n < i → required v n
  have hm : Antitone a := fun _ _ hle _ hn hi => hn (lt_of_lt_of_le hi hle)
  have ha (i : ℕ) : v (a i) := by
    induction i with
    | zero =>
      obtain ⟨p,hp⟩ := hv
      exact h.upward hp (fun n _ hn => (Nat.not_lt_zero n hn).elim)
    | succ i ih =>
      by_cases hi : required v i
      · exact h.upward ih (fun n hn hn' => by
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn') with hl|rfl
          · exact hn hl
          · exact hi)
      unfold required at hi
      push Not at hi
      obtain ⟨p,hp,hnp⟩ := hi
      apply h.upward (h.inter ih hp)
      intro n hn hn'
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn') with hl|rfl
      · exact hn.1 hl
      · exact (hnp hn.2).elim
  intro p
  exact ⟨fun hp n hn => hn p hp, fun hp => h.upward (h.limit a hm ha)
    (fun n hn => hp n (hn (n+1) (Nat.lt_succ_self n)))⟩

def requireRows (s : ℕ → Prop) : Completion :=
  app K (⨆ n : {n // s n}, app (app C I) (numeral n.val))

theorem verdict_requireRows (s : ℕ → Prop) :
    Verdict (requireRows s) (fun p => ∀ n, s n → p n) := by
  intro x
  rw [act, requireRows, k_apply, iSup_app_left]
  simp only [tran_apply, identity_apply]
  exact ⟨fun h n hn => le_antisymm ((le_iSup (fun i : {i // s i} => app x (numeral i.val))
    ⟨n,hn⟩).trans_eq h) (embed_bot_le _),
    fun h => le_antisymm (iSup_le fun n => (h _ n.property).le) (embed_bot_le _)⟩

/-- All extensional zero tests are constant false or conjunctions of fixed rows. -/
theorem verdict_iff (v : (ℕ → Prop) → Prop) :
    (∃ f, Verdict f v) ↔ (∀ p, ¬ v p) ∨ ∃ s : ℕ → Prop, ∀ p, v p ↔ ∀ n, s n → p n := by
  constructor
  · rintro ⟨f,h⟩
    by_cases he : ∃ p, v p
    · exact .inr ⟨_, h.principal he⟩
    · exact .inl (not_exists.mp he)
  rintro (h|⟨s,h⟩)
  · refine ⟨TOP, fun x => iff_of_false ?_ (h _)⟩
    rw [act, top_apply, top_apply]
    exact fun e => Behavior.bot_ne_top (embedding.injective e.symm)
  · exact ⟨requireRows s, fun x => (verdict_requireRows s x).trans (h _).symm⟩

end Hstar.Observation.Completion.Cut
