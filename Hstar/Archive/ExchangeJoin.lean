module

public import Hstar.Bohm.Eta
public import Hstar.GeneratedPairs
public import Mathlib.Order.GaloisConnection.Defs
import Hstar.AdjointPairs
import Hstar.Bohm.Cover
import Hstar.Bohm.SpineMeet
import Hstar.Pair.Approximation
import Hstar.Semi
import Mathlib.Data.Nat.Basic

/-!
# Joint reconstruction of identity and exchange

The greatest definable lower bound of I and C is λf x y. f BOT BOT.
A generated adjunction for this bound jointly covers the admissible
retraction I ⊔ C. The proof uses finite normal trees, retaining both
comparison environments together, and then observational density.
-/

@[expose] public section

set_option maxRecDepth 2000

namespace Hstar

def swapThree : Fin 3 → Fin 3 :=
  Fin.cases 1 (Fin.cases 0 (fun _ => 2))

private theorem swapThree_injective : Function.Injective swapThree := by
  change ∀ i j : Fin 3, swapThree i = swapThree j → i = j
  decide

def Bohm.etaSwapThree (b : Bohm 0) : Bohm 0 :=
  .lam (.lam (.lam (b.etaBodyThree.rename swapThree)))

def Bohm.trimTwo : Bohm 0 :=
  .lam (.kon (.kon (.head 0 (.cons .bot (.cons .bot .nil)))))

namespace Observation.Behavior

open scoped Algebra

def trimTwo : Behavior := Bohm.trimTwo.denote Fin.elim0

theorem trimTwo_apply (f x y : Behavior) :
    app (app (app trimTwo f) x) y = app (app f ⊥) ⊥ := by
  rw [trimTwo, Bohm.trimTwo, Bohm.denote_lam_apply, Bohm.denote_kon_apply,
    Bohm.denote_kon_apply, Bohm.denote_head_values]
  simp only [BohmArgs.values, Bohm.denote_bot, applyList, Fin.cases_zero]

theorem trimTwo_le_identity : trimTwo ≤ Algebra.denote .identity := by
  apply Algebra.le_of_app_le
  intro f
  apply Algebra.le_of_app_le
  intro x
  apply Algebra.le_of_app_le
  intro y
  change app (app (app trimTwo f) x) y ≤
    app (app (app (Algebra.denote .identity) f) x) y
  rw [trimTwo_apply, identity_apply]
  exact app_mono (app_mono le_rfl _root_.bot_le) _root_.bot_le

theorem trimTwo_le_exchange : trimTwo ≤ Algebra.denote .c := by
  apply Algebra.le_of_app_le
  intro f
  apply Algebra.le_of_app_le
  intro x
  apply Algebra.le_of_app_le
  intro y
  change app (app (app trimTwo f) x) y ≤ Algebra.denote .c ⬝ f ⬝ x ⬝ y
  rw [trimTwo_apply, Algebra.c_apply]
  exact app_mono (app_mono le_rfl _root_.bot_le) _root_.bot_le

theorem denote_etaSwapThree (b : Bohm 0) : b.etaSwapThree.denote Fin.elim0 =
    Algebra.comp (Algebra.denote .c) (b.denote Fin.elim0) := by
  apply ext
  intro f
  apply ext
  intro x
  apply ext
  intro y
  rw [Bohm.etaSwapThree, Bohm.denote_lam_apply, Bohm.denote_lam_apply,
    Bohm.denote_lam_apply, Bohm.denote_rename, Bohm.denote_etaBodyThree]
  rw [comp_apply]
  change _ = Algebra.denote .c ⬝ (b.denote Fin.elim0 ⬝ f) ⬝ x ⬝ y
  rw [Algebra.c_apply]
  rfl

theorem bohm_le_identity_exchange (b : Bohm 0)
    (hi : b.denote Fin.elim0 ≤ Algebra.denote .identity)
    (hc : b.denote Fin.elim0 ≤ Algebra.denote .c) : b.denote Fin.elim0 ≤ trimTwo := by
  let body := b.etaBodyThree
  have h₁ : etaCompare body.weight body (2 : Fin 3) [1, 0] = true := by
    have hw : b.etaThree.weight ≤ body.weight + 3 := by
      change body.weight + 1 + 1 + 1 ≤ body.weight + 3
      omega
    have hh := (identityCompare_iff (body.weight + 3) b.etaThree hw).mpr
      (by rw [Bohm.denote_etaThree]; exact hi)
    change etaCompare body.weight body (2 : Fin 3) [1, 0] = true at hh
    exact hh
  have h₂ : etaCompare body.weight body (2 : Fin 3) [0, 1] = true := by
    have hw : b.etaSwapThree.weight ≤ body.weight + 3 := by
      change (body.rename swapThree).weight + 1 + 1 + 1 ≤ body.weight + 3
      rw [Bohm.weight_rename]
    have hh := (identityCompare_iff (body.weight + 3) b.etaSwapThree hw).mpr (by
      rw [denote_etaSwapThree]
      exact (admissible_galois_right_iff exchange_galois _).mpr hc)
    change etaCompare body.weight (body.rename swapThree) (2 : Fin 3) [1, 0] = true at hh
    have he := etaCompare_rename body.weight body swapThree swapThree_injective (2 : Fin 3) [0, 1]
    change etaCompare body.weight (body.rename swapThree) (2 : Fin 3) [1, 0] =
      etaCompare body.weight body (2 : Fin 3) [0, 1] at he
    rw [he] at hh
    exact hh
  rw [← Bohm.denote_etaThree b]
  apply Algebra.le_of_app_le
  intro f
  apply Algebra.le_of_app_le
  intro x
  apply Algebra.le_of_app_le
  intro y
  change app (app (app (b.etaThree.denote Fin.elim0) f) x) y ≤
    app (app (app trimTwo f) x) y
  rw [Bohm.etaThree, Bohm.denote_lam_apply, Bohm.denote_lam_apply,
    Bohm.denote_lam_apply, trimTwo_apply]
  have hh := etaCompare_spine_meet body.weight body (2 : Fin 3) [(1, 0), (0, 1)] h₁ h₂
    (Fin.cases y (Fin.cases x (Fin.cases f Fin.elim0)))
  exact hh

/-- The common-section bound is valid for arbitrary definable behaviors. -/
theorem identity_exchange_bound (s : Behavior)
    (hi : s ≤ Algebra.denote .identity) (hc : s ≤ Algebra.denote .c) : s ≤ trimTwo := by
  induction s using Quotient.inductionOn with | h code
  change ofCode code ≤ trimTwo
  have hd : trimTwo = (Algebra.denote Bohm.trimTwo.compile : Behavior) :=
    (Bohm.denote_compile Bohm.trimTwo).symm
  rw [hd, denote_eq]
  change Less code (.ofTerm Bohm.trimTwo.compile)
  apply bohm_density
  intro b hb
  have hh := bohm_le_identity_exchange b (hb.trans hi) (hb.trans hc)
  change b.denote Fin.elim0 ≤ ofCode (.ofTerm Bohm.trimTwo.compile)
  rw [← denote_eq, Bohm.denote_compile]
  exact hh

theorem le_trimTwo_iff (s : Behavior) :
    s ≤ trimTwo ↔ s ≤ Algebra.denote .identity ∧ s ≤ Algebra.denote .c :=
  ⟨fun h => ⟨h.trans trimTwo_le_identity, h.trans trimTwo_le_exchange⟩,
    fun h => identity_exchange_bound s h.1 h.2⟩

def trimTwoPair : PairData := composePair (prePair ((⊥ : Behavior), ⊤))
  (postPair (prePair ((⊥ : Behavior), ⊤)))

theorem trimTwoPair_generated : GeneratedPair trimTwoPair :=
  safety_generated.pre.comp safety_generated.pre.post

theorem trimTwoPair_galois : GaloisConnection (app trimTwoPair.1) (app trimTwoPair.2) :=
  galois_comp (galois_pre safety_galois) (galois_post (galois_pre safety_galois))

theorem trimTwoPair_section : trimTwoPair.2 = trimTwo := by
  apply ext
  intro f
  apply ext
  intro x
  apply ext
  intro y
  rw [trimTwo_apply]
  change app (app (app (Algebra.comp
    (app (Algebra.denote .b) (app (Algebra.denote .cb) (⊥ : Behavior)))
    (app (Algebra.denote .cb) (⊥ : Behavior))) f) x) y = _
  rw [comp_apply]
  change Algebra.denote .b ⬝ (Algebra.denote .cb ⬝ (⊥ : Behavior)) ⬝
    (Algebra.denote .cb ⬝ (⊥ : Behavior) ⬝ f) ⬝ x ⬝ y = _
  simp only [Algebra.b_apply, Algebra.cb_apply]
  change app (app f (app (⊥ : Behavior) x)) (app (⊥ : Behavior) y) = app (app f ⊥) ⊥
  rw [bot_apply, bot_apply]

/-- Both joined branches are covered jointly with their shared section. -/
theorem admissible_identity_exchange_join_le_generated (s : Behavior)
    (h : Algebra.Admissible ((Algebra.denote .identity : Behavior) ⊔ Algebra.denote .c) s) :
    Algebra.pair ((Algebra.denote .identity : Behavior) ⊔ Algebra.denote .c) s ≤
      generatedPairs := by
  obtain ⟨hi, hc⟩ := (Algebra.admissible_sup_left _ _ _).mp h
  have hs : s ≤ trimTwo := identity_exchange_bound s
    ((admissible_galois_right_iff identity_galois s).mp hi)
    ((admissible_galois_right_iff exchange_galois s).mp hc)
  have ht : Algebra.Admissible
      ((Algebra.denote .identity : Behavior) ⊔ Algebra.denote .c) trimTwo :=
    (Algebra.admissible_sup_left _ _ _).mpr
      ⟨(admissible_galois_right_iff identity_galois _).mpr trimTwo_le_identity,
        (admissible_galois_right_iff exchange_galois _).mpr trimTwo_le_exchange⟩
  have ht' : Algebra.Admissible
      ((Algebra.denote .identity : Behavior) ⊔ Algebra.denote .c) trimTwoPair.2 := by
    rw [trimTwoPair_section]
    exact ht
  have hr := (admissible_galois_left_iff trimTwoPair_galois _).mp ht'
  have hs' : s ≤ trimTwoPair.2 := by rw [trimTwoPair_section]; exact hs
  exact (pair_mono hr hs').trans trimTwoPair_generated.le_generatedPairs

end Observation.Behavior
end Hstar
