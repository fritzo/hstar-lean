module

public import Hstar.Oracle.CompletedTypes
import Hstar.Hereditary.CodeUniversal
import Hstar.A.Reduction

/-! # Admissible-pair casts on completed terms

The finite-observation cover of the type constructor still applies when
its generator calls completed constants. Binary join preservation lets a
completed function combine the observations it needs from different
members of a cover.
-/

@[expose] public noncomputable section

namespace Hstar.Observation.OTerm

open Behavior

variable {ι : Sort*} {X : ι → Behavior}

local notation "I" => (Algebra.denote Term.identity : Behavior)

def joinTerm (s t : OTerm) : OTerm := .app (.app (.const (Algebra.denote .j)) s) t

theorem interp_joinTerm (o : Behavior) (s t : OTerm) :
    interp o (joinTerm s t) = interp o s ⊔ interp o t :=
  j_apply _ _

theorem osem_joinTerm (s t : OTerm) : osem X (joinTerm s t) = osem X s ⊔ osem X t := by
  simp only [osem, interp_joinTerm, Completion.embed_sup, iSup_sup_eq]

/-- Preservation of binary joins on completed arguments. -/
def JoinPreserving (X : ι → Behavior) (f : OTerm) : Prop :=
  ∀ x y, osem X (.app f (joinTerm x y)) = osem X (joinTerm (.app f x) (.app f y))

theorem joinPreserving_of_interp {f : OTerm} (hf : ∀ o, PreservesJoin (interp o f)) :
    JoinPreserving X f := by
  intro x y
  apply osem_eq_of_forall_interp
  intro o
  simpa only [interp, interp_joinTerm] using hf o (interp o x) (interp o y)

theorem joinPreserving_const_iff [Nonempty ι] (b : Behavior) :
    JoinPreserving X (.const b) ↔ PreservesJoin b := by
  refine ⟨fun h x y => ?_, fun h => joinPreserving_of_interp (fun _ => h)⟩
  have he := h (.const x) (.const y)
  simp only [osem, interp, interp_joinTerm, iSup_const] at he
  exact Completion.embedding.injective he

theorem osem_compTerm_mono [Nonempty ι] (hX : Directed (· ≤ ·) X)
    {a b c d : OTerm} (ha : osem X a ≤ osem X c) (hb : osem X b ≤ osem X d) :
    osem X (compTerm a b) ≤ osem X (compTerm c d) :=
  osem_app_le hX (osem_app_le hX le_rfl ha) hb

/-- The generator instance at a retraction and section. -/
abbrev instanceTerm (g r s : OTerm) : OTerm := .app (.app g r) s

/-- Apply the type constructor to a completed generator. -/
abbrev castTerm (g : OTerm) : OTerm := .app (.const aConstructor) g

theorem osem_app_instance_le (g x : OTerm) {r s : Behavior} (h : Algebra.Admissible r s) :
    osem X (.app (instanceTerm g (.const r) (.const s)) x) ≤ osem X (.app (castTerm g) x) :=
  osem_le_of_forall_interp fun o => aBind_instance_le (interp o g) [interp o x] h

theorem osem_instance_le (g : OTerm) {r s : Behavior} (h : Algebra.Admissible r s) :
    osem X (instanceTerm g (.const r) (.const s)) ≤ osem X (castTerm g) :=
  osem_le_of_forall_interp fun o => aBind_instance_le (interp o g) [] h

theorem exists_joinPair_of_osem_app_trace (g x : OTerm) {args : List Code}
    (h : args ∈ (osem X (.app (castTerm g) x)).carrier) :
    ∃ r s : Behavior, Algebra.Admissible r s ∧ PreservesJoin r ∧
      args ∈ (osem X (.app (instanceTerm g (.const r) (.const s)) x)).carrier := by
  obtain ⟨i, hi⟩ := (Completion.mem_iSup _ _).mp h
  obtain ⟨r, s, hrs, hj, ha⟩ := Hereditary.exists_joinPair_of_trace (interp (X i) g) [interp (X i) x]
    ((Completion.mem_embed _ _).mp hi)
  exact ⟨r, s, hrs, hj, embed_le_osem X _ i ((Completion.mem_embed _ _).mpr ha)⟩

theorem osem_cast_app_le_of_joinPairs {g x : OTerm} {z : Completion}
    (h : ∀ r s : Behavior, Algebra.Admissible r s → PreservesJoin r →
      osem X (.app (instanceTerm g (.const r) (.const s)) x) ≤ z) :
    osem X (.app (castTerm g) x) ≤ z := by
  intro args ha
  obtain ⟨r, s, hrs, hj, hi⟩ := exists_joinPair_of_osem_app_trace g x ha
  exact h r s hrs hj hi

/-- A binary-join-preserving function can use any nonempty trace cover by
pure arguments whose completed images lie below the target. -/
theorem JoinPreserving.app_le_of_trace_cover {f x : OTerm} {z : Completion}
    (hj : JoinPreserving X f) (hne : ∃ y : Behavior, osem X (.app f (.const y)) ≤ z)
    (hcover : ∀ args ∈ (osem X x).carrier,
      ∃ y : Behavior, args ∈ y.traces ∧ osem X (.app f (.const y)) ≤ z) :
    osem X (.app f x) ≤ z := by
  let Good := {y : Behavior // osem X (.app f (.const y)) ≤ z}
  have : Nonempty Good := by
    obtain ⟨y, hy⟩ := hne
    exact ⟨⟨y, hy⟩⟩
  have hdir : Directed (· ≤ ·) (fun y : Good => y.1) := by
    intro a b
    have hg : osem X (.app f (.const (a.1 ⊔ b.1))) ≤ z := by
      -- The completed function sees the same join at constant arguments.
      have he := osem_eq_of_forall_interp (X := X)
        (s := .app f (.const (a.1 ⊔ b.1))) (t := .app f (joinTerm (.const a.1) (.const b.1)))
        (fun o => congrArg (Behavior.app (interp o f)) (j_apply a.1 b.1).symm)
      rw [he, hj, osem_joinTerm]
      exact sup_le a.2 b.2
    exact ⟨⟨a.1 ⊔ b.1, hg⟩, le_sup_left, le_sup_right⟩
  refine iSup_le fun i => ?_
  have hc : Completion.embed (interp (X i) x) ≤ ⨆ y : Good, Completion.embed y.1 := by
    intro args ha
    have hi := embed_le_osem X x i ha
    obtain ⟨y, hy, hz⟩ := hcover args hi
    exact (Completion.mem_iSup _ _).mpr ⟨⟨y, hz⟩, (Completion.mem_embed _ _).mpr hy⟩
  exact (Completion.embed_app_le_iSup hdir (interp (X i) f) hc).trans
    (iSup_le fun y : Good => (embed_le_osem X (.app f (.const y.1)) i).trans y.2)

/-- A completed join-preserving function can act on a cast by testing its
admissible instances with join-preserving retractions. -/
theorem JoinPreserving.app_cast_le_of_joinPairs [Nonempty ι] (hX : Directed (· ≤ ·) X)
    {f g x : OTerm} {z : Completion} (hj : JoinPreserving X f)
    (h : ∀ r s : Behavior, Algebra.Admissible r s → PreservesJoin r →
      osem X (.app f (.app (instanceTerm g (.const r) (.const s)) x)) ≤ z) :
    osem X (.app f (.app (castTerm g) x)) ≤ z := by
  apply hj.app_le_of_trace_cover
  · have hb : osem X (.const (⊥ : Behavior)) ≤
        osem X (.app (instanceTerm g (.const I) (.const I)) x) := by
      rw [osem_const]
      exact Completion.embed_bot_le _
    exact ⟨⊥, (osem_app_le hX le_rfl hb).trans
      (h I I Algebra.admissible_identity identity_preservesJoin)⟩
  · intro args ha
    obtain ⟨r, s, hrs, hjoin, hi⟩ := exists_joinPair_of_osem_app_trace g x ha
    let y : OTerm := .app (instanceTerm g (.const r) (.const s)) x
    obtain ⟨i, hi⟩ := (Completion.mem_iSup _ _).mp hi
    exact ⟨interp (X i) y, (Completion.mem_embed _ _).mp hi,
      (osem_app_le hX le_rfl ((osem_const _).le.trans (embed_le_osem X y i))).trans
        (h r s hrs hjoin)⟩

theorem joinPreserving_cast_of_instances {g : OTerm}
    (h : ∀ r s : Behavior, Algebra.Admissible r s → PreservesJoin r →
      JoinPreserving X (instanceTerm g (.const r) (.const s))) :
    JoinPreserving X (castTerm g) := by
  intro x y
  rw [osem_joinTerm]
  apply le_antisymm
  · apply osem_cast_app_le_of_joinPairs
    intro r s hrs hj
    rw [h r s hrs hj, osem_joinTerm]
    exact sup_le_sup (osem_app_instance_le g x hrs) (osem_app_instance_le g y hrs)
  · exact sup_le
      (osem_le_of_forall_interp fun o => app_mono le_rfl
        (show interp o x ≤ interp o (joinTerm x y) by rw [interp_joinTerm]; exact le_sup_left))
      (osem_le_of_forall_interp fun o => app_mono le_rfl
        (show interp o y ≤ interp o (joinTerm x y) by rw [interp_joinTerm]; exact le_sup_right))

/-- Extensivity and absorption of pairs of instances imply that a
join-preserving completed cast is a closure. -/
theorem osem_cast_closure_of_absorbs [Nonempty ι] (hX : Directed (· ≤ ·) X) {g : OTerm}
    (hI : osem X (.const I) ≤ osem X (castTerm g)) (hj : JoinPreserving X (castTerm g))
    (hm : ∀ r s t u : Behavior, Algebra.Admissible r s → Algebra.Admissible t u →
      osem X (compTerm (instanceTerm g (.const r) (.const s)) (instanceTerm g (.const t) (.const u))) ≤
      osem X (castTerm g)) :
    osem X (.app (.const V) (castTerm g)) = osem X (castTerm g) := by
  have he (x : OTerm) : osem X x ≤ osem X (.app (castTerm g) x) :=
    (osem_eq_of_forall_interp fun o => (Behavior.identity_apply (interp o x)).symm).le.trans
      (osem_app_le hX hI le_rfl)
  apply osem_closure_of_extensive_idempotent hX he
  intro x
  refine (hj.app_cast_le_of_joinPairs hX ?_).antisymm (he _)
  intro t u htu _
  apply osem_cast_app_le_of_joinPairs
  intro r s hrs _
  rw [← osem_comp_apply]
  exact osem_app_le hX (hm r s t u hrs htu) le_rfl

end Hstar.Observation.OTerm
