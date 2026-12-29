module

public import Hstar.Oracle.StreamNames
import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.GuardedGeneration

/-! # Continuous maps on streams

Every continuous map lifts to a single completed program on all stream
representatives. Conversely, an operation correct even on canonical tables
can only compute a continuous map when output letters are separated.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.StreamOrder
open PartrecCompiler (num eqC eq_num)
local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "C" => embed (Algebra.denote Term.c)

variable {α β : Type} {a : α → Completion} {b : β → Completion}

theorem Separated.injective (ha : Separated a) : Function.Injective a := by
  intro i j e
  obtain ⟨p,hi,hj⟩ := ha i
  by_contra ne
  rw [e, hj j (Ne.symm ne)] at hi
  exact Plotkin.idB_ne_bot (embedding.injective hi.symm)

theorem num_separated : Separated (fun i => embed (num i)) := by
  intro i
  refine ⟨embed (Behavior.app eqC (num i)), ?_, fun j h => ?_⟩
  · rw [app_embed, eq_num, ite_eq_left rfl]
  rw [app_embed, eq_num, ite_eq_right (Ne.symm h)]

variable [TopologicalSpace α] [DiscreteTopology α] [TopologicalSpace β] [DiscreteTopology β]

/-- Select a letter's fiber and return its prescribed value. -/
theorem lift_coordinate (ha : Separated a) (b : β → Completion) {F : (ℕ → α) → β}
    (h : Continuous F) : ∃ p, ∀ s x, Names a s x → app p x = b (F s) := by
  choose t ht using fun j : β => select_open ha ((isOpen_discrete {j}).preimage h)
  refine ⟨⨆ j, app (app C (t j)) (b j), fun s x hx => ?_⟩
  rw [iSup_app_left]
  refine le_antisymm (iSup_le fun j => ?_) (le_iSup_of_le (F s) ?_)
  · rw [tran_apply]
    by_cases e : F s = j
    · rw [(ht j s x hx).1 e, identity_apply, e]
    rw [(ht j s x hx).2 e, bot_apply]
    exact embed_bot_le _
  rw [tran_apply, (ht (F s) s x hx).1 rfl, identity_apply]

theorem lift_continuous (ha : Separated a) (b : β → Completion) {F : (ℕ → α) → (ℕ → β)}
    (h : Continuous F) : ∃ p, ∀ s x, Names a s x → Names b (F s) (app p x) := by
  choose f hf using fun n => lift_coordinate ha b ((continuous_apply n).comp h)
  refine ⟨Kernel.pack f, fun s x hx n => ?_⟩
  rw [Kernel.pack_at, hf n s x hx]
  rfl

omit [DiscreteTopology β] in
theorem continuous_of_tables (hb : Separated b) {F : (ℕ → α) → (ℕ → β)}
    (p : Completion) (h : ∀ s, Names b (F s) (app p (table a s))) : Continuous F := by
  apply continuous_pi
  intro n
  apply continuous_def.mpr
  intro U _
  apply isOpen_iff_forall_mem_open.mpr
  intro s hs
  obtain ⟨q,hq,off⟩ := hb (F s n)
  let f := comp q (comp (app Generation.box (embed (num n))) p)
  have e (t) : app f (table a t) = app q (b (F t n)) := by
    unfold f
    rw [comp_apply, comp_apply, Generation.box_at, h t n]
  refine ⟨_, ?_, open_live a f, ?_⟩
  · intro t ht
    by_cases he : F t n = F s n
    · exact (show F t n ∈ U from he.symm ▸ (show F s n ∈ U from hs))
    exact (ht ((e t).trans (off _ he))).elim
  exact fun he => Plotkin.idB_ne_bot (embedding.injective (((e s).trans hq).symm.trans he))

theorem lift_iff (ha : Separated a) (hb : Separated b) (F : (ℕ → α) → (ℕ → β)) :
    (∃ p, ∀ s x, Names a s x → Names b (F s) (app p x)) ↔ Continuous F := by
  refine ⟨?_, lift_continuous ha b⟩
  rintro ⟨p,hp⟩
  exact continuous_of_tables hb p fun s => hp s _ (names_table a s)

end Hstar.Observation.Completion.StreamOrder
