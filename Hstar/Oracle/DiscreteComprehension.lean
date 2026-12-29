module

public import Hstar.Oracle.ShallowLogic
import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Which carriers admit shallow comprehension?

One open formula, disequality with a parameter, detects exactly the carriers
supporting every comprehension instance in the completed observation model.
The point separators can be chosen in the original calculus. The set witnesses
obtained by joining them need only exist in the completion.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion

local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

/-- One finite program must isolate each point from the whole carrier at once. -/
def Isolated (D : Completion → Prop) : Prop :=
  ∀ x, D x → ∃ p : Behavior, ∀ y, D y → (app (embed p) y = BOT ↔ y ≠ x)

/-- Arbitrary relative subsets are zero sets. -/
def HasKernels (D : Completion → Prop) : Prop :=
  ∀ P : Completion → Prop, ∃ p, ∀ x, D x → (app p x = BOT ↔ P x)

variable {D : Completion → Prop}

/-- A completed observation that succeeds has a finite lower witness. -/
theorem isolated_of_singletons
    (h : ∀ x, D x → ∃ p, ∀ y, D y → (app p y = BOT ↔ y ≠ x)) : Isolated D := by
  intro x hx
  obtain ⟨p, hp⟩ := h x hx
  have live : ¬ ∀ u : Below p, app (embed u.val) x = BOT := by
    intro dead
    apply (hp x hx).mp _ rfl
    conv_lhs => rw [← iSup_embed_below p, iSup_app_left]
    exact le_antisymm (iSup_le fun u => (dead u).le) (embed_bot_le _)
  obtain ⟨u, hu⟩ := not_forall.mp live
  refine ⟨u.val, fun y hy => ⟨fun e he => hu (he ▸ e), fun ne => ?_⟩⟩
  exact le_antisymm ((app_mono u.property le_rfl).trans_eq ((hp y hy).mpr ne)) (embed_bot_le _)

theorem hasKernels_iff : HasKernels D ↔ Isolated D := by
  refine ⟨fun h => isolated_of_singletons fun x _ => h (· ≠ x), ?_⟩
  intro h P
  choose p hp using fun x : {x // D x ∧ ¬ P x} => h x.val x.property.1
  refine ⟨⨆ x, embed (p x), fun y hy => ?_⟩
  rw [iSup_app_left]
  constructor
  · intro e
    by_contra hn
    let i : {x // D x ∧ ¬ P x} := ⟨y, hy, hn⟩
    exact (hp i y hy).mp (le_antisymm ((le_iSup _ i).trans_eq e) (embed_bot_le _)) rfl
  intro hP
  refine le_antisymm (iSup_le fun i => ((hp i y hy).mpr ?_).le) (embed_bot_le _)
  exact fun he => i.property.2 (he ▸ hP)

theorem Isolated.antichain (h : Isolated D) {x y : Completion}
    (hx : D x) (hy : D y) (le : x ≤ y) : x = y := by
  obtain ⟨p, hp⟩ := h x hx
  by_contra ne
  exact (hp x hx).mp (le_antisymm ((app_mono le_rfl le).trans_eq ((hp y hy).mpr (Ne.symm ne)))
    (embed_bot_le _)) rfl

/-- A bare closure admits unrestricted kernels on its fixed points
only if it sends everything to the greatest value. -/
theorem kernels_fixed_iff (c : Completion) (hc : ∀ x, x ≤ app c x)
    (hi : ∀ x, app c (app c x) = app c x) :
    HasKernels (fun x => app c x = x) ↔ ∀ x, app c x = TOP := by
  constructor
  · intro hk x
    have ht := le_antisymm (le_embed_top _) (hc TOP)
    exact (hasKernels_iff.mp hk).antichain (hi x) ht (le_embed_top _)
  intro h P
  by_cases hp : P TOP
  · refine ⟨BOT, fun x hx => ?_⟩
    rw [← hx, h, bot_apply]
    exact iff_of_true rfl hp
  refine ⟨TOP, fun x hx => ?_⟩
  rw [← hx, h, top_apply]
  exact iff_of_false (fun e => Behavior.bot_ne_top (embedding.injective e.symm)) hp

theorem DiscreteTestable.isolated {α : Type} (T : DiscreteTestable α) :
    Isolated (fun x => ∃ a, x = embed (T.encode a)) := by
  rintro _ ⟨a, rfl⟩
  refine ⟨Behavior.app T.eq (T.encode a), ?_⟩
  rintro _ ⟨b, rfl⟩
  rw [app_embed, T.eq_encode]
  by_cases h : a = b
  · subst b
    rw [ite_eq_left rfl]
    exact iff_of_false (fun e => Plotkin.idB_ne_bot (embedding.injective e)) (fun ne => ne rfl)
  rw [ite_eq_right h]
  exact iff_of_true rfl (fun e => h (T.encode_injective (embedding.injective e.symm)))

namespace Shallow.Basis

variable {U : Type} {domain : Option U} (b : Basis U domain)

/-- Relativize a binder by a formula on the value itself. -/
def over (d φ : U) : U := b.all (b.imp (b.dot d b.hd) φ)

/-- Comprehension keeps the parameter environment when it inserts a set. -/
def collect (d φ : U) : U :=
  b.existsS (b.over d (b.iff (b.mem b.v0 b.v1)
    (b.dot φ (b.push b.hd (b.dot b.tl b.tl)))))

/-- The parameter is the whole tail environment. -/
def unequal : U := b.neg (b.eq b.hd b.tl)

variable {d φ : Completion}

theorem decodes_over (hd : ∀ x, Decodes (app d x) (D x)) {e : Completion}
    {P : Completion → Prop} (hp : ∀ x, Decodes (app φ (pair x e)) (P x)) :
    Decodes (app (concrete.over d φ) e) (∀ x, D x → P x) := by
  rw [over, all_at]
  refine .all fun x => ?_
  rw [Cut.OpenModel.body_at, imp_at]
  refine .imp ?_ (hp x)
  change Decodes (app (comp d concrete.hd) (pair x e)) _
  rw [comp_apply, hd_pair]
  exact hd x

theorem decodes_collect (hd : ∀ x, Decodes (app d x) (D x)) {e : Completion}
    {P : Completion → Prop} (hp : ∀ x, Decodes (app φ (pair x e)) (P x)) :
    Decodes (app (concrete.collect d φ) e)
      (∃ p, ∀ x, D x → (app p x = BOT ↔ P x)) := by
  refine decodes_existsS fun p =>
    decodes_over hd (P := fun x => app p x = BOT ↔ P x) fun x => ?_
  refine decodes_iff ?_ ?_
  · have hm := decodes_mem concrete.v0 concrete.v1 (pair x (pair p e))
    rwa [v0_at, v1_at] at hm
  change Decodes (app (comp φ (concrete.push concrete.hd (comp concrete.tl concrete.tl)))
    (pair x (pair p e))) _
  rw [comp_apply, push_at, hd_pair, comp_apply, tl_pair, tl_pair]
  exact hp x

/-- A single shallow sentence with a free parameter is an exact test for
comprehension in the model. -/
theorem unequal_iff_isolated (hd : ∀ x, Decodes (app d x) (D x)) :
    Valid (concrete.collect d concrete.unequal) ↔ Isolated D := by
  have hdec (e : Completion) := decodes_collect hd (φ := concrete.unequal) (e := e)
    (P := fun x => x ≠ e) fun x => by
      apply decodes_neg
      have h := decodes_eq concrete.hd concrete.tl (pair x e)
      rwa [hd_pair, tl_pair] at h
  constructor
  · intro h
    apply isolated_of_singletons
    intro x _
    obtain ⟨P, he, hp⟩ := h x
    exact (Decodes.unique he (hdec x)) ▸ hp
  exact fun hi e => ⟨_, hdec e, hasKernels_iff.mpr hi (· ≠ e)⟩

theorem comprehension_iff (hd : ∀ x, Decodes (app d x) (D x)) :
    (∀ φ, concrete.Form Valid φ → Valid (concrete.collect d φ)) ↔
      Valid (concrete.collect d concrete.unequal) := by
  constructor
  · exact fun h => h _ (checked.form_neg (checked.form_eq _ _))
  intro h φ hf e
  choose P hp using fun x => (form_iff φ).mp hf (pair x e)
  exact ⟨_, decodes_collect hd hp, hasKernels_iff.mpr ((unequal_iff_isolated hd).mp h) P⟩

end Shallow.Basis
end Hstar.Observation.Completion
