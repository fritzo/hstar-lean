module

public import Hstar.Oracle.SemisetOperations
public import Hstar.Oracle.CodeIndex

/-! # Representative independence for partial semisets

Consumers receive free syntax one tree at a time. The order observed by
all extensional consumers is exactly inclusion after saturation.
-/

@[expose] public noncomputable section

namespace Hstar.Semiset

open Observation Observation.Behavior PlotkinFlat ClosedLambda
open Completion (embed)

/-- Every spelling in a nonempty sample represents the same behavior. -/
def Represents (s : Set Term) (x : Behavior) : Prop :=
  s.Nonempty ∧ ∀ t ∈ s, Algebra.denote t = x

/-- The consumer factors through contextual equality on free codes. -/
def Extensional (f : Completion) : Prop :=
  ∀ t u : Term, (Algebra.denote t : Behavior) = Algebra.denote u →
    Completion.app f (embed (quote t)) = Completion.app f (embed (quote u))

variable {s r : Set Term} {x y : Behavior} {f : Completion}

theorem Represents.consume_eq (hs : Represents s x) {z : Completion}
    (h : ∀ t, Algebra.denote t = x → Completion.app f (embed (quote t)) = z) :
    Completion.app (pack s) f = z := by
  rw [consume]
  obtain ⟨⟨u, hu⟩, he⟩ := hs
  exact le_antisymm (iSup_le fun t => iSup_le fun ht => (h t (he t ht)).le)
    (le_iSup_of_le u (le_iSup_of_le hu (h u (he u hu)).ge))

theorem represents_full (x : Behavior) : Represents {t | Algebra.denote t = x} x :=
  ⟨⟨termOf x, denote_termOf x⟩, fun _ ht => ht⟩

theorem Extensional.partial_eq (hf : Extensional f) (hs : Represents s x) :
    Completion.app (pack s) f = Completion.app (name x) f :=
  hs.consume_eq fun t ht => ((represents_full x).consume_eq fun u hu =>
    hf u t (hu.trans ht.symm)).symm

theorem extensional_iff (f : Completion) : Extensional f ↔
    ∀ (s : Set Term) (x : Behavior), Represents s x →
      Completion.app (pack s) f = Completion.app (name x) f := by
  refine ⟨fun hf _ _ => hf.partial_eq, fun h t u he => ?_⟩
  have single (v : Term) : Completion.app f (embed (quote v)) =
      Completion.app (name (Algebra.denote v)) f := by
    have hv : Represents {v} (Algebra.denote v) :=
      ⟨⟨v, rfl⟩, by rintro w (rfl : w = v); rfl⟩
    rw [← h _ _ hv, consume, iSup_singleton]
  rw [single t, single u, he]

theorem Index.consume_view {α : Type} (g : Index α) {t : Term} {i : α}
    (ht : g.lookup t = some i) (hf : Extensional f) :
    Completion.app (g.view i) f = Completion.app (name (g.value i)) f :=
  hf.partial_eq ⟨⟨t, ht⟩, fun _ hu => g.sound hu⟩

theorem expand_apply (t : Term) :
    Completion.app (sem expand) (embed (quote t)) = name (Algebra.denote t) := by
  have h := expand_name t
  change sem (.app expand (.const (quote t))) = _ at h
  rwa [sem_app, show sem (.const (quote t)) = _ from OTerm.osem_const _] at h

theorem expand_extensional : Extensional (sem expand) := by
  intro t u h
  rw [expand_apply, expand_apply, h]

theorem consume_expand (s : Set Term) :
    Completion.app (pack s) (sem expand) = pack (saturate s) := by
  simp only [consume, expand_apply]
  refine le_antisymm (iSup_le fun t => iSup_le fun ht =>
    pack_mono fun u hu => ⟨t, ht, hu⟩) (iSup_le fun u => iSup_le fun hu => ?_)
  obtain ⟨t, ht, he⟩ := hu
  exact le_iSup_of_le t (le_iSup_of_le ht (member_le he))

/-- One fixed oracle program separates every failure of inclusion,
including on mixed or empty samples with no assumed realizer. -/
theorem consumer_le_iff (s r : Set Term) :
    (∀ f, Extensional f → Completion.app (pack s) f ≤ Completion.app (pack r) f) ↔
      saturate s ⊆ saturate r := by
  constructor
  · intro h
    simpa only [consume_expand, pack_le_iff] using h _ expand_extensional
  · intro h f hf
    rw [consume, consume]
    refine iSup_le fun t => iSup_le fun ht => ?_
    obtain ⟨u, hu, he⟩ := h (subset_saturate s ht)
    exact le_iSup_of_le u (le_iSup_of_le hu (hf t u he).le)

/-- A code-valued computation may return different spellings. Feeding
them to the next consumer only requires inclusion after saturation. -/
def bind (s : Set Term) (k : Term → Set Term) : Set Term :=
  {u | ∃ t ∈ s, u ∈ k t}

/-- Exact implementation by semiset application on every packed input. -/
theorem consume_bind (s : Set Term) {k : Term → Set Term}
    (hk : ∀ t, Completion.app f (embed (quote t)) = pack (k t)) :
    Completion.app (pack s) f = pack (bind s k) := by
  simp only [consume, hk]
  refine le_antisymm (iSup_le fun t => iSup_le fun ht =>
    pack_mono fun u hu => ⟨t, ht, hu⟩) (iSup_le fun u => iSup_le fun hu => ?_)
  obtain ⟨t, ht, he⟩ := hu
  exact le_iSup_of_le t (le_iSup_of_le ht (member_le he))

theorem bind_mono {k l : Term → Set Term} (hs : saturate s ⊆ saturate r)
    (hk : ∀ t u, (Algebra.denote t : Behavior) = Algebra.denote u →
      saturate (k t) ⊆ saturate (l u)) :
    saturate (bind s k) ⊆ saturate (bind r l) := by
  rintro v ⟨w, ⟨t, ht, hw⟩, hv⟩
  obtain ⟨u, hu, he⟩ := hs (subset_saturate s ht)
  obtain ⟨z, hz, eq⟩ := hk t u he (show v ∈ saturate (k t) from ⟨w, hw, hv⟩)
  exact ⟨z, ⟨u, hu, hz⟩, eq⟩

theorem Represents.bind {k : Term → Set Term} (hs : Represents s x)
    (hk : ∀ t, Algebra.denote t = x → Represents (k t) y) :
    Represents (Semiset.bind s k) y := by
  obtain ⟨⟨t, ht⟩, he⟩ := hs
  obtain ⟨u, hu⟩ := (hk t (he t ht)).1
  refine ⟨⟨u, t, ht, hu⟩, ?_⟩
  rintro v ⟨w, hw, hv⟩
  exact (hk w (he w hw)).2 v hv

/-- Application can stay unsaturated until a client needs the full name. -/
theorem Represents.apply (hs : Represents s x) (hr : Represents r y) :
    Represents (Semiset.bind s fun t => Semiset.bind r fun u => {Term.app t u}) (app x y) := by
  refine hs.bind fun t ht => hr.bind fun u hu => ⟨⟨_, rfl⟩, ?_⟩
  rintro v (rfl : v = Term.app t u)
  subst x y
  rfl

private theorem consume_sample {a op : OTerm} {z : Completion} (ha : sem a = pack s)
    (hs : Represents s x)
    (h : ∀ t, Algebra.denote t = x → sem (.app op (.const (quote t))) = z) :
    sem (.app a op) = z := by
  rw [sem_app, ha]
  refine hs.consume_eq fun t ht => ?_
  simpa only [sem_app, show ∀ b, sem (.const b) = embed b from OTerm.osem_const] using h t ht

theorem binary_partial {a b op : OTerm} {z : Completion} (ha : sem a = pack s)
    (hb : sem b = pack r) (hs : Represents s x) (hr : Represents r y)
    (h : ∀ t u, Algebra.denote t = x → Algebra.denote u = y →
      sem (.app (.app op (.const (quote t))) (.const (quote u))) = z) :
    sem (binary op a b) = z := by
  refine consume_sample ha hs fun t ht => ?_
  rw [show sem (.app (OTerm.compTerm b op) (.const (quote t))) =
    sem (.app b (.app op (.const (quote t)))) from OTerm.osem_comp_apply _ _ _]
  exact consume_sample hb hr fun u hu => h t u ht hu

theorem compare_partial {a b : OTerm} (ha : sem a = pack s) (hb : sem b = pack r)
    (hs : Represents s x) (hr : Represents r y) :
    sem (compareCode a b) = QLess.verdict (embed x ≤ sem (QLess.prog y)) := by
  refine binary_partial ha hb hs hr fun t u ht hu => ?_
  subst x y
  exact QLess.QLESS_eq t u

end Hstar.Semiset
