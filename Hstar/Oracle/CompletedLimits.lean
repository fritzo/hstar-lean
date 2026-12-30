module

public import Hstar.A.CompletedPairs
import Hstar.Oracle.Transfer

/-! # Simultaneous approximation of completed expressions

An index chooses one lower approximation of each completed value.
All occurrences of a value share its approximation. Pointwise joins give
a common refinement, including for the two arguments of application.
-/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion

theorem app_mono {f g x y : Completion} (hf : f ≤ g) (hx : x ≤ y) : app f x ≤ app g y :=
  iSup_le fun a => iSup_le fun b => embed_app_le (a.property.trans hf) (b.property.trans hx)

theorem app_left (f : Completion) (x : Behavior) :
    app f (embed x) = ⨆ b : Below f, embed (Behavior.app b.val x) := by
  refine le_antisymm (iSup_le fun b => iSup_le fun c => le_iSup_of_le b ?_)
    (iSup_le fun b => embed_app_le b.property le_rfl)
  exact (embed_le_iff _ _).mpr (Behavior.app_mono le_rfl ((embed_le_iff _ _).mp c.property))

theorem app_right (f : Behavior) (x : Completion) :
    app (embed f) x = ⨆ b : Below x, embed (Behavior.app f b.val) := by
  refine le_antisymm (iSup_le fun b => iSup_le fun c => le_iSup_of_le c ?_)
    (iSup_le fun c => embed_app_le le_rfl c.property)
  exact (embed_le_iff _ _).mpr (Behavior.app_mono ((embed_le_iff _ _).mp b.property) le_rfl)

theorem le_of_app_le {f g : Completion} (h : ∀ x, app f x ≤ app g x) : f ≤ g := by
  have cons (v : Completion) (t : Code) (ts : List Code) :
      t :: ts ∈ v.carrier ↔ ts ∈ (app v (embed (Behavior.ofCode t))).carrier := by
    rw [app_left, mem_iSup]
    constructor
    · intro ht
      obtain ⟨b, hb, hv⟩ := v.covered ht
      exact ⟨⟨b, hv⟩, (Behavior.mem_traces_app _ _ _).mpr hb⟩
    · rintro ⟨b, hb⟩
      exact b.property ((Behavior.mem_traces_app _ _ _).mp hb)
  have nil (v : Completion) : [] ∈ v.carrier ↔ [Code.top] ∈ v.carrier := by
    constructor
    · intro ht
      obtain ⟨b, hb, hv⟩ := v.covered ht
      exact hv ((Behavior.mem_traces_app _ _ _).mp ((Behavior.nil_mem_traces_iff b).mp hb))
    · intro ht
      obtain ⟨b, hb, hv⟩ := v.covered ht
      exact hv ((Behavior.nil_mem_traces_iff b).mpr ((Behavior.mem_traces_app _ _ _).mpr hb))
  intro args ha
  cases args with
  | nil => rw [nil, cons] at ha ⊢; exact h _ ha
  | cons => rw [cons] at ha ⊢; exact h _ ha

theorem ext_app {f g : Completion} (h : ∀ x, app f x = app g x) : f = g :=
  le_antisymm (le_of_app_le fun x => (h x).le) (le_of_app_le fun x => (h x).ge)

namespace Approx

abbrev Index := (x : Completion) → Below x

local instance : Nonempty Index := ⟨fun x => ⟨⊥, embed_bot_le x⟩⟩

def merge (i j : Index) : Index := fun x =>
  ⟨(i x).val ⊔ (j x).val, (embed_sup_le_iff _ _ _).mpr ⟨(i x).property, (j x).property⟩⟩

structure Limit (x : Completion) (f : Index → Behavior) : Prop where
  mono : ∀ i j, f i ≤ f (merge i j) ∧ f j ≤ f (merge i j)
  eq : (⨆ i, embed (f i)) = x

variable {x y : Completion} {f g : Index → Behavior}

theorem Limit.directed (h : Limit x f) : Directed (· ≤ ·) f :=
  fun i j => ⟨merge i j, h.mono i j⟩

theorem constant (b : Behavior) : Limit (embed b) (fun _ => b) :=
  ⟨fun _ _ => ⟨le_rfl, le_rfl⟩, iSup_const⟩

theorem value (x : Completion) : Limit x (fun i => (i x).val) := by
  refine ⟨fun _ _ => ⟨le_sup_left, le_sup_right⟩, le_antisymm (iSup_le fun i => (i x).property) ?_⟩
  classical
  refine (iSup_embed_below x).ge.trans (iSup_le fun b => ?_)
  let i : Index := Function.update (fun y => ⟨⊥, embed_bot_le y⟩ : Index) x b
  refine le_iSup_of_le i ?_
  simp [i]

theorem apply (hf : Limit x f) (hg : Limit y g) :
    Limit (app x y) (fun i => Behavior.app (f i) (g i)) := by
  refine ⟨fun i j => ⟨Behavior.app_mono (hf.mono i j).1 (hg.mono i j).1,
    Behavior.app_mono (hf.mono i j).2 (hg.mono i j).2⟩, ?_⟩
  rw [← hf.eq, ← hg.eq, app_iSup_embed _ _ hf.directed hg.directed]
  exact le_antisymm (iSup_le fun i => le_iSup_of_le i (le_iSup_of_le i le_rfl))
    (iSup_le fun i => iSup_le fun j => le_iSup_of_le (merge i j)
      ((embed_le_iff _ _).mpr (Behavior.app_mono (hf.mono i j).1 (hg.mono i j).2)))

theorem compose (hf : Limit x f) (hg : Limit y g) :
    Limit (comp x y) (fun i => Algebra.comp (f i) (g i)) :=
  apply (apply (constant (Algebra.denote .b)) hf) hg

theorem join (hf : Limit x f) (hg : Limit y g) :
    Limit (x ⊔ y) (fun i => f i ⊔ g i) := by
  refine ⟨fun i j => ⟨sup_le_sup (hf.mono i j).1 (hg.mono i j).1,
    sup_le_sup (hf.mono i j).2 (hg.mono i j).2⟩, ?_⟩
  rw [← hf.eq, ← hg.eq]
  simp only [embed_sup, iSup_sup_eq]

theorem eq (hf : Limit x f) (hg : Limit y g) (h : ∀ i, f i = g i) : x = y :=
  hf.eq.symm.trans ((congrArg (fun u => ⨆ i, embed (u i)) (funext h)).trans hg.eq)

theorem le (hf : Limit x f) (hg : Limit y g) (h : ∀ i, f i ≤ g i) : x ≤ y :=
  hf.eq.ge.trans ((iSup_mono fun i => (embed_le_iff _ _).mpr (h i)).trans hg.eq.le)

end Approx

end Hstar.Observation.Completion

/-- Reduce a positive equation or inequality to one shared approximation. -/
macro (name := approximateCompletion) "approximate_completion" : tactic =>
  `(tactic|
    (first | apply Hstar.Observation.Completion.Approx.eq
           | apply Hstar.Observation.Completion.Approx.le
     all_goals
       with_reducible repeat' first
       | apply Hstar.Observation.Completion.Approx.constant
       | apply Hstar.Observation.Completion.Approx.compose
       | apply Hstar.Observation.Completion.Approx.apply
       | apply Hstar.Observation.Completion.Approx.join
       | apply Hstar.Observation.Completion.Approx.value
     intro i))
