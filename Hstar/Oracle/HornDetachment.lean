module

public import Hstar.Oracle.HornFamilies
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.Callback

/-! # Detachment by a single enumeration of antecedents -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Horn

local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "C" => embed (Algebra.denote Term.c)
local notation "B" => embed (Algebra.denote Term.b)
local notation "V" => embed (Algebra.denote Term.closure)

variable {ι : Type}

/-- Each antecedent yields an operator returning an entire row of consequents. -/
def detach (e : Family ι) (arrow : Completion) :=
  app e.enum (whenAt I (comp (app C B) arrow))

theorem detach_le (e : Family ι) (arrow t u : Completion) :
    app (detach e arrow) t ≤ u ↔
      ∀ i, app (app t (e.key i)) (comp t (app arrow (e.key i))) ≤ u := by
  rw [detach, e.apply_eq, iSup_app_left, iSup_le_iff]
  simp only [whenAt_apply, gate_apply, identity_apply, comp_apply, tran_apply]
  rfl

def consequences (e : Family ι) (arrow seed : Completion) :=
  app (app V (detach e arrow)) seed

theorem detached {e : Family ι} {arrow t : Completion}
    (h : app (detach e arrow) t ≤ t) (i : ι) (hi : I ≤ app t (e.key i)) :
    comp t (app arrow (e.key i)) ≤ t :=
  (identity_apply _).ge.trans ((app_mono hi le_rfl).trans ((detach_le _ _ _ _).mp h i))

/-- The two-variable rule for a fixed language needs only a positive
membership witness. The enumerator may be an arbitrary completed value. -/
theorem fixed_detach {e arrow t a : Completion}
    (ht : app (app V (app e (whenAt I (comp (app C B) arrow)))) t = t)
    (ha : app (app C I) a ≤ e) (hit : I ≤ app t a) :
    comp t (app arrow a) ≤ t := by
  let f := whenAt I (comp (app C B) arrow)
  have step := map_closure_le (app e f) t
  change app (app V (app e f)) t = t at ht
  rw [ht] at step
  have h := (app_mono (app_mono ha (le_refl f)) (le_refl t)).trans step
  unfold f at h
  rw [tran_apply, identity_apply, whenAt_apply, gate_apply, identity_apply, comp_apply,
    tran_apply] at h
  exact (identity_apply _).ge.trans ((app_mono hit le_rfl).trans h)

/-- Closure of the address family under implication is needed for exactness. -/
structure Language (ι : Type) extends Family ι where
  arrow : Completion
  form : ι → ι → ι
  forms : ∀ a b, app (app arrow (key a)) (key b) = key (form a b)

namespace Language
variable (l : Language ι) (p : Completion)

def table := consequences l.toFamily l.arrow p

inductive Proof : ι → Type where
  | initial (a : ι) : I ≤ app p (l.key a) → Proof a
  | mp (a b : ι) : Proof a → Proof (l.form a b) → Proof b

theorem cut (a : ι) (ha : I ≤ app (l.table p) (l.key a)) :
    comp (l.table p) (app l.arrow (l.key a)) ≤ l.table p :=
  detached (e := l.toFamily) (map_closure_le _ _) a ha

theorem Proof.sound {l : Language ι} {p : Completion} {a : ι} (d : l.Proof p a) :
    I ≤ app (l.table p) (l.key a) := by
  induction d with
  | initial a h => exact h.trans (app_mono (le_closure _ _) le_rfl)
  | mp a b _ _ ha hb =>
    have h := app_mono (l.cut p a ha) (le_refl (l.key b))
    rw [comp_apply, l.forms] at h
    exact hb.trans h

/-- This invariant is stable under arbitrary joins, including the empty one. -/
def Safe (t : Completion) :=
  ∀ a, app t (l.key a) ≤ I ∧ (¬ Nonempty (l.Proof p a) → app t (l.key a) ≤ BOT)

theorem safe_sup {κ : Type} (f : κ → Completion) (h : ∀ i, l.Safe p (f i)) :
    l.Safe p (⨆ i, f i) := by
  intro a
  rw [iSup_app_left]
  exact ⟨iSup_le fun i => (h i a).1, fun hn => iSup_le fun i => (h i a).2 hn⟩

theorem safe_step {t : Completion} (ht : l.Safe p t) :
    l.Safe p (app (detach l.toFamily l.arrow) t) := by
  rw [detach, Family.apply_eq, iSup_app_left]
  apply l.safe_sup
  intro a b
  rw [whenAt_apply, gate_apply, identity_apply, comp_apply, tran_apply]
  have hh : app (app t (l.key a)) (comp t (app l.arrow (l.key a))) ≤
      comp t (app l.arrow (l.key a)) :=
    (app_mono (ht a).1 le_rfl).trans (identity_apply _).le
  have h := app_mono hh (le_refl (l.key b))
  rw [comp_apply, l.forms] at h
  refine ⟨h.trans (ht _).1, fun hn => ?_⟩
  by_cases ha : Nonempty (l.Proof p a)
  · exact h.trans ((ht _).2 fun ⟨hab⟩ => hn ⟨.mp a b ha.some hab⟩)
  have hb := app_mono ((ht a).2 ha) (le_refl (comp t (app l.arrow (l.key a))))
  rw [bot_apply] at hb
  exact (app_mono hb le_rfl).trans (bot_apply _).le

theorem safe_table (hp : ∀ a, Program.sharp (app p (l.key a))) :
    l.Safe p (l.table p) := by
  let u := ⨆ t : {t // l.Safe p t}, t.val
  have hu : l.Safe p u := l.safe_sup p _ (fun t => t.property)
  have init : l.Safe p p := by
    intro a
    rcases hp a with h | h
    · exact ⟨h.le.trans (embed_bot_le _),fun _ => h.le⟩
    exact ⟨h.le,fun hn => False.elim (hn ⟨.initial a h.ge⟩)⟩
  have bound : l.table p ≤ u :=
    closure_le (le_iSup_of_le ⟨_,init⟩ le_rfl) (le_iSup_of_le ⟨_,l.safe_step p hu⟩ le_rfl)
  intro a
  have h := app_mono bound (le_refl (l.key a))
  exact ⟨h.trans (hu a).1,fun hn => h.trans ((hu a).2 hn)⟩

theorem exact_iff (hp : ∀ a, Program.sharp (app p (l.key a))) (a : ι) :
    I ≤ app (l.table p) (l.key a) ↔ Nonempty (l.Proof p a) := by
  refine ⟨fun h => ?_, fun ⟨d⟩ => d.sound⟩
  by_contra hn
  have hh := h.trans ((l.safe_table p hp a).2 hn)
  rw [embed_le_iff] at hh
  exact Plotkin.idB_ne_bot (le_bot_iff.mp hh)

/-- Compatibility in the consequent suffices. The antecedent stays fixed. -/
theorem transport (r : ι → ι → Prop)
    (hform : ∀ a b c, r b c → r (l.form a b) (l.form a c))
    (hseed : ∀ b c, r b c → I ≤ app p (l.key b) → I ≤ app p (l.key c))
    {b c : ι} (d : l.Proof p b) (h : r b c) : Nonempty (l.Proof p c) := by
  induction d generalizing c with
  | initial a ha => exact ⟨.initial c (hseed a c h ha)⟩
  | mp a b da _ _ ih =>
    obtain ⟨d⟩ := ih (hform a b c h)
    exact ⟨.mp a c da d⟩

/-- If implication is ordinary application modulo evaluation, a single
bottom fact suffices to derive every address. -/
theorem application_collapse (v : ι → Completion) (b : ι) (hb : v b = BOT)
    (happ : ∀ x y, v (l.form x y) = app (v x) (v y))
    (hp : ∀ x, v x = BOT → I ≤ app p (l.key x)) (x : ι) :
    I ≤ app (l.table p) (l.key x) := by
  have h : v (l.form b x) = BOT := by rw [happ, hb, bot_apply]
  exact Proof.sound (.mp b x (.initial _ (hp b hb)) (.initial _ (hp _ h)))

/-- A pair-valued implication cannot match the bottom seed. -/
theorem pair_stable (v : ι → Completion)
    (hpair : ∀ x y, v (l.form x y) = pair (v x) (v y))
    (hp : ∀ x, Program.sharp (app p (l.key x)))
    (hb : ∀ x, I ≤ app p (l.key x) ↔ v x = BOT) (x : ι) :
    I ≤ app (l.table p) (l.key x) ↔ v x = BOT := by
  rw [l.exact_iff p hp]
  refine ⟨?_, fun h => ⟨.initial x ((hb x).mpr h)⟩⟩
  rintro ⟨d⟩
  induction d with
  | initial a ha => exact (hb a).mp ha
  | mp a b _ _ _ h =>
    rw [hpair] at h
    have he := congrArg (fun t => app t (app K (app K I))) h
    rw [pair_at, k_apply, k_apply, bot_apply] at he
    exact False.elim (Plotkin.idB_ne_bot (embedding.injective he))

end Language

theorem pair_order (a b c d : Completion) :
    pair a b ≤ pair c d ↔ a ≤ c ∧ b ≤ d := by
  constructor
  · intro h
    have hl := app_mono h (le_refl K)
    have hr := app_mono h (le_refl (app K I))
    rw [pair_at, pair_at, k_apply, k_apply] at hl
    rw [pair_at, pair_at, k_apply, identity_apply, k_apply, identity_apply] at hr
    exact ⟨hl,hr⟩
  exact fun h => app_mono (app_mono le_rfl h.1) h.2

end Hstar.Observation.Completion.Horn
