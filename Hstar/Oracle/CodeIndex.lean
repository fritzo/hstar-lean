module

public import Hstar.Oracle.SemisetClosure

/-! # Unary code indices under equality merges

Use the existing term lookup of a prover. Only the interpretation of an
object as a semiset mentions a set of spellings. A missing lookup gives
no evidence for either equality or inequality.
-/

@[expose] public noncomputable section

namespace Hstar.Semiset

open Observation Observation.Behavior PlotkinFlat Quoting
open Completion (embed)

/-- A partial lookup in the current E-graph, with a semantic invariant for
each successful lookup. The interpretation is proof data for the model. -/
structure Index (α : Type) where
  lookup : Term → Option α
  value : α → Behavior
  sound : ∀ {t i}, lookup t = some i → Algebra.denote t = value i

namespace Index

variable {α β : Type} (g : Index α)

/-- The inverse image describes the meaning of the unary index. -/
def spellings (i : α) : Set Term := {t | g.lookup t = some i}

def view (i : α) : Completion := pack (g.spellings i)

theorem view_le (i : α) : g.view i ≤ name (g.value i) :=
  pack_mono fun _ ht => g.sound ht

theorem view_le_iff {t : Term} {i j : α} (ht : g.lookup t = some i) :
    g.view i ≤ g.view j ↔ i = j := by
  rw [view, view, pack_le_iff]
  exact ⟨fun h => Option.some.inj (ht.symm.trans (h ht)), fun e => e ▸ Set.Subset.rfl⟩

/-- One spelling suffices to evaluate the entire current E-class. -/
theorem eval_view {t : Term} {i : α} (ht : g.lookup t = some i) :
    Completion.app (g.view i) (embed EVAL) = embed (g.value i) := by
  rw [view, consume_pure]
  refine le_antisymm (iSup_le fun u => iSup_le fun hu => ?_) (le_iSup_of_le t (le_iSup_of_le ht ?_))
  · rw [EVAL_quote, g.sound hu]
  · rw [EVAL_quote, g.sound ht]

theorem saturate_spellings {t : Term} {i : α} (ht : g.lookup t = some i) :
    saturate (g.spellings i) = {u | Algebra.denote u = g.value i} := by
  ext u
  exact ⟨fun ⟨_, hv, he⟩ => he.trans (g.sound hv), fun he => ⟨t, ht, he.trans (g.sound ht).symm⟩⟩

theorem cast_view {t : Term} {i : α} (ht : g.lookup t = some i) {x : OTerm} (hx : sem x = g.view i) :
    sem (.app cast x) = name (g.value i) := by
  rw [cast_spec hx, g.saturate_spellings ht]
  rfl

/-- The application index needs just one witnessed application, even
when the E-classes have many other spellings. -/
theorem application {t u : Term} {i j k : α} (ht : g.lookup t = some i) (hu : g.lookup u = some j)
    (hk : g.lookup (.app t u) = some k) :
    g.value k = app (g.value i) (g.value j) := by
  rw [← g.sound hk, ← g.sound ht, ← g.sound hu]
  rfl

/-- Old handles map to new handles, with possible insertions and merges. -/
def Extends (g' : Index β) (m : α → β) : Prop :=
  ∀ ⦃t i⦄, g.lookup t = some i → g'.lookup t = some (m i)

theorem view_mono {g' : Index β} {m : α → β} (h : g.Extends g' m) (i : α) :
    g.view i ≤ g'.view (m i) := pack_mono fun _ ht => h ht

/-- A pure relabeling or merge takes exactly the join of its old E-classes. -/
theorem merge_view (g' : Index β) (m : α → β) (h : ∀ t, g'.lookup t = (g.lookup t).map m) (j : β) :
    g'.view j = ⨆ i, ⨆ _ : m i = j, g.view i := by
  apply le_antisymm
  · refine iSup_le fun t => iSup_le fun ht => ?_
    change g'.lookup t = some j at ht
    rw [h, Option.map_eq_some_iff] at ht
    obtain ⟨i, hi, hm⟩ := ht
    exact le_iSup_of_le i (le_iSup_of_le hm (member_le hi))
  · refine iSup_le fun i => iSup_le fun hm => pack_mono fun t ht => ?_
    change g.lookup t = some i at ht
    change g'.lookup t = some j
    rw [h, ht, Option.map_some, hm]

/-- A full contextual equivalence class is reached in the limit exactly when each spelling
eventually appears. Sound partial tables need no completeness assumption. -/
theorem limit_iff {ι : Type} (stage : ι → Index α) (key : ι → α) (x : Behavior)
    (h : ∀ n, (stage n).value (key n) = x) :
    (⨆ n, (stage n).view (key n)) = name x ↔
      ∀ t, Algebra.denote t = x → ∃ n, (stage n).lookup t = some (key n) := by
  let s : Set Term := {t | ∃ n, (stage n).lookup t = some (key n)}
  have he : (⨆ n, (stage n).view (key n)) = pack s := by
    refine le_antisymm (iSup_le fun n => pack_mono fun _ ht => ⟨n, ht⟩) ?_
    refine iSup_le fun t => iSup_le fun ht => ?_
    obtain ⟨n, hn⟩ := ht
    exact le_iSup_of_le n (member_le hn)
  rw [he, le_antisymm_iff, name, pack_le_iff, pack_le_iff]
  refine and_iff_right ?_
  rintro t ⟨n, hn⟩
  exact ((stage n).sound hn).trans (h n)

end Index

end Hstar.Semiset
