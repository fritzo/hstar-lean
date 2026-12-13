module

public import Hstar.A.CompletedPairs
public import Hstar.Pomagma.Completed
import Hstar.A.Join
import Hstar.A.Reduction
import Hstar.Hereditary.CodeUniversal
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedOrder
import Hstar.Pomagma.CompletedTypes

/-! # Admissible pair instances and additive casts -/

@[expose] public noncomputable section

namespace Hstar.Pomagma.Completed

open Observation
open Completion

local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "B" => embed (Algebra.denote Term.b)
local notation "A" => embed Behavior.aConstructor
local notation "CB" => embed (Behavior.app (Algebra.denote Term.c) (Algebra.denote Term.b))

theorem instance_le (g : Completion) {r s : Behavior} (hrs : Algebra.Admissible r s) :
    inst g (embed r) (embed s) ≤ app A g := by
  unfold inst
  approximate_completion
  rename_i i
  exact Behavior.aBind_instance_le (i g).val [] hrs

theorem cast_le {g z : Completion} (h : ∀ r s : Behavior, Algebra.Admissible r s →
    Behavior.PreservesJoin r → inst g (embed r) (embed s) ≤ z) : app A g ≤ z := by
  rw [app_right]
  refine iSup_le fun b => ?_
  intro args ha
  obtain ⟨r, s, hrs, hj, hx⟩ := Hereditary.exists_joinPair_of_trace b.val [] ha
  exact h r s hrs hj (embed_app_le (embed_app_le b.property le_rfl) le_rfl hx)

theorem cast_app_le {g x z : Completion} (h : ∀ r s : Behavior, Algebra.Admissible r s →
    Behavior.PreservesJoin r → app (inst g (embed r) (embed s)) x ≤ z) : app (app A g) x ≤ z := by
  rw [app_app_embed]
  refine iSup_le fun b => iSup_le fun c => ?_
  intro args ha
  obtain ⟨r, s, hrs, hj, hx⟩ := Hereditary.exists_joinPair_of_trace b.val [c.val] ha
  exact h r s hrs hj (embed_app_le (embed_app_le (embed_app_le b.property le_rfl) le_rfl) c.property hx)

/-- A nonempty cover by good inputs suffices for an additive consumer. -/
theorem additive.cover {f x z : Completion} (hf : additive f)
    (hb : app f BOT ≤ z) (hc : ∀ args ∈ x.carrier, ∃ y : Completion, args ∈ y.carrier ∧ app f y ≤ z) :
    app f x ≤ z := by
  let Good := {b : Behavior // app f (embed b) ≤ z}
  have hd : Directed (· ≤ ·) (fun b : Good => b.val) := by
    intro b c
    have h : app f (embed (b.val ⊔ c.val)) ≤ z := by
      rw [embed_sup, hf]
      exact sup_le b.property c.property
    exact ⟨⟨_, h⟩, le_sup_left, le_sup_right⟩
  have hne : Nonempty Good := ⟨⟨⊥, hb⟩⟩
  have he : x ≤ ⨆ b : Good, embed b.val := by
    intro args ha
    obtain ⟨y, hy, hz⟩ := hc args ha
    obtain ⟨b, hx, hby⟩ := y.covered hy
    exact (mem_iSup _ _).mpr ⟨⟨b, (app_mono le_rfl hby).trans hz⟩, hx⟩
  refine iSup_le fun t => iSup_le fun b => ?_
  exact (embed_app_le_iSup hd t.val (b.property.trans he)).trans
    (iSup_le fun y => (embed_app_le t.property le_rfl).trans y.property)

theorem additive.map_cast {f g z : Completion} (hf : additive f)
    (h : ∀ r s : Behavior, Algebra.Admissible r s → app f (inst g (embed r) (embed s)) ≤ z) :
    app f (app A g) ≤ z := by
  apply hf.cover ((app_mono le_rfl (embed_bot_le _)).trans (h _ _ Algebra.admissible_identity))
  intro args ha
  rw [app_right, mem_iSup] at ha
  obtain ⟨b, hb⟩ := ha
  obtain ⟨r, s, hrs, _, hx⟩ := Hereditary.exists_joinPair_of_trace b.val [] hb
  exact ⟨_, embed_app_le (embed_app_le b.property le_rfl) le_rfl hx, h r s hrs⟩

theorem comp_cast_le {f g z : Completion} (hf : additive f)
    (h : ∀ r s : Behavior, Algebra.Admissible r s → comp f (inst g (embed r) (embed s)) ≤ z) :
    comp f (app A g) ≤ z := by
  apply le_of_app_le
  intro x
  rw [Completion.comp_apply]
  have hh (r s : Behavior) (hrs : Algebra.Admissible r s) :
      app f (app (inst g (embed r) (embed s)) x) ≤ app z x := by
    rw [← Completion.comp_apply]
    exact app_mono (h r s hrs) le_rfl
  apply hf.cover ((app_mono le_rfl (embed_bot_le _)).trans (hh _ _ Algebra.admissible_identity))
  intro args ha
  rw [app_app_embed, mem_iSup] at ha
  obtain ⟨b, hb⟩ := ha
  obtain ⟨c, hc⟩ := (mem_iSup _ _).mp hb
  obtain ⟨r, s, hrs, _, hx⟩ := Hereditary.exists_joinPair_of_trace b.val [c.val] hc
  exact ⟨_, embed_app_le (embed_app_le (embed_app_le b.property le_rfl) le_rfl) c.property hx, hh r s hrs⟩

theorem additive_bind {t : Completion} (ht : additive t) (f : Completion) :
    app t (app A f) = app A (comp (app B t) f) := by
  have he (r s) : inst (comp (app B t) f) r s = app t (inst f r s) := by
    rw [inst, Completion.comp_apply, b_eval, inst]
  apply le_antisymm
  · apply ht.map_cast
    intro r s hrs
    rw [← he]
    exact instance_le _ hrs
  · apply cast_le
    intro r s hrs _
    rw [he]
    exact app_mono le_rfl (instance_le f hrs)

theorem additive_pair {t : Completion} (ht : additive t)
    (hp : comp (app B t) (embed (Algebra.denote .pair)) = embed (Algebra.denote .pair)) :
    app t A = A := by
  have he : app A (embed (Algebra.denote .pair)) = A := by
    rw [app_embed, Behavior.aBind_pair]
  simpa only [hp, he] using additive_bind ht (embed (Algebra.denote .pair))

theorem cast_comp_le {g f z : Completion}
    (h : ∀ r s : Behavior, Algebra.Admissible r s → comp (inst g (embed r) (embed s)) f ≤ z) :
    comp (app A g) f ≤ z := by
  apply le_of_app_le
  intro x
  rw [Completion.comp_apply]
  apply cast_app_le
  intro r s hrs _
  rw [← Completion.comp_apply]
  exact app_mono (h _ _ hrs) le_rfl

theorem cast_closure {g : Completion} (he : I ≤ app A g) (hj : additive (app A g))
    (hm : ∀ r s t u : Behavior, Algebra.Admissible r s → Algebra.Admissible t u →
      comp (inst g (embed r) (embed s)) (inst g (embed t) (embed u)) ≤ app A g) :
    app V (app A g) = app A g := by
  have h : comp (app A g) (app A g) ≤ app A g :=
    comp_cast_le hj fun t u htu => cast_comp_le fun r s hrs => hm _ _ _ _ hrs htu
  apply closure_of_extensive
  · exact fun x => (Completion.identity_apply _).ge.trans (app_mono he le_rfl)
  · intro x
    rw [← Completion.comp_apply]
    exact app_mono h le_rfl

/-- Two independent admissible pair choices for a mixed composition. -/
abbrev mixed (g h : Completion) : Completion :=
  comp (app B A) (comp (app B (app CB h)) (comp (app B B) (comp (app B B) g)))

private theorem outer (g h r s : Completion) :
    inst (mixed g h) r s = app A (app (app B (app B (app B (inst g r s)))) h) := by
  simp only [mixed, inst, Completion.comp_apply, b_eval, cb_apply]
  rfl

private theorem inner (f h t u : Completion) :
    inst (app (app B (app B (app B f))) h) t u = comp f (inst h t u) := by
  simp only [inst, b_eval]
  rfl

theorem mixed_bound (g h : Completion) {r s t u : Behavior}
    (hrs : Algebra.Admissible r s) (htu : Algebra.Admissible t u) :
    comp (inst g (embed r) (embed s)) (inst h (embed t) (embed u)) ≤ app A (mixed g h) := by
  refine le_trans ?_ (instance_le _ hrs)
  rw [outer, ← inner]
  exact instance_le _ htu

theorem mixed_eq {g : Completion} (h : Completion) (hg : additive (app A g)) :
    comp (app A g) (app A h) = app A (mixed g h) := by
  apply le_antisymm
  · exact comp_cast_le hg fun _ _ htu => cast_comp_le fun _ _ hrs => mixed_bound _ _ hrs htu
  · apply cast_le
    intro r s hrs _
    rw [outer]
    apply cast_le
    intro t u htu _
    rw [inner]
    exact comp_mono (instance_le g hrs) (instance_le h htu)

theorem mixed_closure {g : Completion} (hg : additive (app A g))
    (hm : app A (mixed g g) ≤ app A g) (hi : I ≤ app A g) :
    app V (app A g) = app A g :=
  cast_closure hi hg fun _ _ _ _ hrs htu => (mixed_bound _ _ hrs htu).trans hm

end Hstar.Pomagma.Completed
