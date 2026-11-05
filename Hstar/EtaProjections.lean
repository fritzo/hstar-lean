module

public import Hstar.CandidatePairs
public import Hstar.EtaCompare
import Hstar.BohmCover
import Hstar.BohmStrictness
import Hstar.HeadReadback
import Hstar.Semi
import Mathlib.Order.Fin.Basic

/-!
# Idempotence below identity

A successful finite eta comparison factors through a closed projection
built from BOT, I, joins, and the arrow operation. Every such projection
is idempotent. Observational Böhm density extends this to all definable
behaviors below I, where composition consequently computes binary meets.
-/

@[expose] public section

namespace Hstar

inductive EtaProjection where
  | bot
  | identity
  | join (a b : EtaProjection)
  | arrow (domain codomain : EtaProjection)

namespace Observation.Behavior

open scoped Algebra

def projectionArrow (a b : Behavior) : Behavior :=
  Algebra.comp (app (Algebra.denote .b) b) (app (Algebra.denote .cb) a)

theorem projectionArrow_apply (a b f x : Behavior) :
    app (app (projectionArrow a b) f) x = app b (app f (app a x)) := by
  rw [projectionArrow, comp_apply]
  change Algebra.denote .b ⬝ b ⬝ (Algebra.denote .cb ⬝ a ⬝ f) ⬝ x = _
  rw [Algebra.b_apply, Algebra.cb_apply]
  rfl

theorem applyList_sup (f g : Behavior) (xs : List Behavior) :
    applyList (f ⊔ g) xs = applyList f xs ⊔ applyList g xs := by
  induction xs generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    change applyList (app (f ⊔ g) x) xs = _
    rw [sup_app, ih]
    rfl

end Observation.Behavior

def EtaProjection.denote : EtaProjection → Observation.Behavior
  | .bot => ⊥
  | .identity => Algebra.denote .identity
  | .join a b => a.denote ⊔ b.denote
  | .arrow a b => Observation.Behavior.projectionArrow a.denote b.denote

namespace Observation.Behavior

theorem EtaProjection_le_identity (p : EtaProjection) : p.denote ≤ Algebra.denote .identity := by
  induction p with
  | bot => exact _root_.bot_le
  | identity => exact le_rfl
  | join a b ha hb => exact sup_le ha hb
  | arrow a b ha hb =>
    apply Algebra.le_of_app_le
    intro f
    apply Algebra.le_of_app_le
    intro x
    change app (app (projectionArrow a.denote b.denote) f) x ≤
      app (app (Algebra.denote .identity) f) x
    rw [projectionArrow_apply, identity_apply]
    have hb' : app b.denote (app f (app a.denote x)) ≤ app f (app a.denote x) := by
      simpa only [identity_apply] using app_mono hb (le_rfl : app f (app a.denote x) ≤ _)
    exact hb'.trans (app_mono le_rfl (by simpa only [identity_apply] using app_mono ha (le_rfl : x ≤ x)))

theorem EtaProjection_idempotent (p : EtaProjection) :
    Algebra.comp p.denote p.denote = p.denote := by
  induction p with
  | bot =>
    apply ext
    intro x
    rw [comp_apply]
    simp only [EtaProjection.denote, bot_apply]
  | identity => exact Algebra.identity_comp _
  | join a b ha hb =>
    apply le_antisymm
    · exact (Algebra.comp_mono (EtaProjection_le_identity _) le_rfl).trans_eq (Algebra.identity_comp _)
    · apply sup_le
      · rw [← ha]
        exact Algebra.comp_mono le_sup_left le_sup_left
      · rw [← hb]
        exact Algebra.comp_mono le_sup_right le_sup_right
  | arrow a b ha hb =>
    have ha' (x : Behavior) : app a.denote (app a.denote x) = app a.denote x := by
      simpa only [comp_apply] using congrArg (fun f => app f x) ha
    have hb' (x : Behavior) : app b.denote (app b.denote x) = app b.denote x := by
      simpa only [comp_apply] using congrArg (fun f => app f x) hb
    apply ext
    intro f
    apply ext
    intro x
    change app (app (Algebra.comp (projectionArrow a.denote b.denote)
      (projectionArrow a.denote b.denote)) f) x = app (app (projectionArrow a.denote b.denote) f) x
    rw [comp_apply, projectionArrow_apply, projectionArrow_apply, projectionArrow_apply, ha', hb']

private theorem args_test_projection {n : Nat} (check : Bohm n → Fin n → Bool)
    (hcheck : ∀ b i, check b i = true → ∃ p : EtaProjection,
      ∀ env : Fin n → Behavior, b.denote env = app p.denote (env i))
    (bs : BohmArgs n) (xs : List (Fin n)) (h : bs.test check xs = true) :
    ∃ p : EtaProjection, ∀ (env : Fin n → Behavior) (f : Behavior),
      applyList (app p.denote f) (xs.map env) = applyList f (bs.values env) := by
  cases bs with
  | nil =>
    cases xs with
    | nil => exact ⟨.identity, fun _ f => identity_apply f⟩
    | cons i xs => cases h
  | cons b bs =>
    cases xs with
    | nil => cases h
    | cons i xs =>
      obtain ⟨hb, hbs⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨a, ha⟩ := hcheck b i hb
      obtain ⟨c, hc⟩ := args_test_projection check hcheck bs xs hbs
      refine ⟨.arrow a c, ?_⟩
      intro env f
      change applyList (app (app (projectionArrow a.denote c.denote) f) (env i)) (xs.map env) =
        applyList (app f (b.denote env)) (bs.values env)
      rw [projectionArrow_apply, hc, ha]

/-- The factor is chosen once, before the environment or any observations. -/
theorem etaCompare_projection (fuel : Nat) {n : Nat} (b : Bohm n) (v : Fin n)
    (xs : List (Fin n)) (h : etaCompare fuel b v xs = true) :
    ∃ p : EtaProjection, ∀ env : Fin n → Behavior,
      b.denote env = applyList (app p.denote (env v)) (xs.map env) := by
  induction fuel generalizing n b v xs with
  | zero => cases h
  | succ fuel ih =>
    cases b with
    | bot =>
      refine ⟨.bot, ?_⟩
      intro env
      rw [Bohm.denote_bot]
      change ⊥ = applyList (app (⊥ : Behavior) (env v)) (xs.map env)
      rw [bot_apply, applyList_bot]
    | top => cases h
    | join a b =>
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨p, hp⟩ := ih a v xs ha
      obtain ⟨q, hq⟩ := ih b v xs hb
      refine ⟨.join p q, ?_⟩
      intro env
      rw [Bohm.denote_join, hp, hq]
      change _ = applyList (app (p.denote ⊔ q.denote) (env v)) (xs.map env)
      rw [sup_app, applyList_sup]
    | lam b =>
      obtain ⟨p, hp⟩ := ih b v.succ (xs.map Fin.succ ++ [0]) h
      refine ⟨p, ?_⟩
      intro env
      apply ext
      intro x
      rw [Bohm.denote_lam_apply, hp, Fin.cases_succ, eta_values_extend, applyList_append]
      rfl
    | kon b =>
      obtain ⟨p, hp⟩ := ih (b.rename Fin.succ) v.succ (xs.map Fin.succ ++ [0]) h
      refine ⟨p, ?_⟩
      intro env
      apply ext
      intro x
      rw [Bohm.denote_kon_apply]
      have hh := hp (Fin.cases x env)
      rw [Bohm.denote_rename, Fin.cases_succ, eta_values_extend, applyList_append] at hh
      exact hh
    | head w bs =>
      obtain ⟨hw, hbs⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨p, hp⟩ := args_test_projection (fun b i => etaCompare fuel b i [])
        (fun b i hb => ih b i [] hb) bs xs hbs
      refine ⟨p, ?_⟩
      intro env
      rw [Bohm.denote_head_values, beq_iff_eq.mp hw]
      exact (hp env (env v)).symm

theorem identityCompare_projection (fuel : Nat) (b : Bohm 0)
    (h : identityCompare fuel b = true) :
    ∃ p : EtaProjection, b.denote Fin.elim0 = p.denote := by
  induction fuel generalizing b with
  | zero => cases h
  | succ fuel ih =>
    cases b with
    | bot => exact ⟨.bot, Bohm.denote_bot _⟩
    | top => cases h
    | join a b =>
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨p, hp⟩ := ih a ha
      obtain ⟨q, hq⟩ := ih b hb
      exact ⟨.join p q, by rw [Bohm.denote_join, hp, hq]; rfl⟩
    | lam b =>
      obtain ⟨p, hp⟩ := etaCompare_projection fuel b 0 [] h
      refine ⟨p, ?_⟩
      apply ext
      intro x
      rw [Bohm.denote_lam_apply, hp]
      rfl
    | kon b =>
      obtain ⟨p, hp⟩ := etaCompare_projection fuel (b.rename (m := 1) Fin.elim0) 0 [] h
      refine ⟨p, ?_⟩
      apply ext
      intro x
      rw [Bohm.denote_kon_apply]
      have hh := hp (Fin.cases x Fin.elim0)
      rw [Bohm.denote_rename] at hh
      have he : (fun i : Fin 0 => (Fin.cases x Fin.elim0 : Fin 1 → Behavior) (Fin.elim0 i)) =
          Fin.elim0 := funext (fun i => Fin.elim0 i)
      rw [he] at hh
      exact hh
    | head v _ => exact Fin.elim0 v

theorem bohm_le_identity_projection (b : Bohm 0)
    (h : b.denote Fin.elim0 ≤ Algebra.denote .identity) :
    ∃ p : EtaProjection, b.denote Fin.elim0 = p.denote :=
  identityCompare_projection b.weight b ((identityCompare_iff b.weight b le_rfl).mpr h)

theorem le_of_bohm_bounds {f g : Behavior}
    (h : ∀ b : Bohm 0, b.denote Fin.elim0 ≤ f → b.denote Fin.elim0 ≤ g) : f ≤ g := by
  induction f using Quotient.inductionOn with | h f
  induction g using Quotient.inductionOn with | h g
  exact bohm_density f g h

/-- Every definable map below identity is an idempotent projection. -/
theorem comp_self_of_le_identity (f : Behavior) (h : f ≤ Algebra.denote .identity) :
    Algebra.comp f f = f := by
  apply le_antisymm
  · exact (Algebra.comp_mono h le_rfl).trans_eq (Algebra.identity_comp f)
  · apply le_of_bohm_bounds
    intro b hb
    obtain ⟨p, hp⟩ := bohm_le_identity_projection b (hb.trans h)
    rw [hp] at hb ⊢
    rw [← EtaProjection_idempotent p]
    exact Algebra.comp_mono hb hb

/-- Composition is the greatest lower bound within the interval below I. -/
theorem le_comp_iff_of_le_identity {f g h : Behavior}
    (hf : f ≤ Algebra.denote .identity) (hg : g ≤ Algebra.denote .identity) :
    h ≤ Algebra.comp f g ↔ h ≤ f ∧ h ≤ g := by
  constructor
  · intro hh
    exact ⟨hh.trans ((Algebra.comp_mono le_rfl hg).trans_eq (Algebra.comp_identity f)),
      hh.trans ((Algebra.comp_mono hf le_rfl).trans_eq (Algebra.identity_comp g))⟩
  · rintro ⟨hhf, hhg⟩
    rw [← comp_self_of_le_identity h (hhf.trans hf)]
    exact Algebra.comp_mono hhf hhg

theorem comp_comm_of_le_identity {f g : Behavior}
    (hf : f ≤ Algebra.denote .identity) (hg : g ≤ Algebra.denote .identity) :
    Algebra.comp f g = Algebra.comp g f := by
  apply le_antisymm
  · exact (le_comp_iff_of_le_identity hg hf).mpr
      ⟨(le_comp_iff_of_le_identity hf hg).mp le_rfl |>.2,
        (le_comp_iff_of_le_identity hf hg).mp le_rfl |>.1⟩
  · exact (le_comp_iff_of_le_identity hf hg).mpr
      ⟨(le_comp_iff_of_le_identity hg hf).mp le_rfl |>.2,
        (le_comp_iff_of_le_identity hg hf).mp le_rfl |>.1⟩

end Observation.Behavior
end Hstar
