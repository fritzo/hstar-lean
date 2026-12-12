module

public import Hstar.Oracle.EGraph
public import Hstar.Oracle.QuotationCharacterization

/-! # Comparing partial E-classes and reusing application entries -/

@[expose] public noncomputable section

namespace Hstar.Semiset

open Observation Observation.Behavior PlotkinFlat Quoting
open QLess (Table meaning verdict qlessTable)

private theorem consume_at {R : Table} {x : OTerm} {s : Set Term}
    (hx : meaning R x = pack s) (f : OTerm) :
    meaning R (.app x f) = ⨆ t ∈ s, meaning R (.app f (.const (quote t))) := by
  have ha (a b : OTerm) : meaning R (.app a b) = Completion.app (meaning R a) (meaning R b) :=
    (Completion.app_osem (QLess.directed_approx R) _ _).symm
  simp only [ha, hx, consume, show ∀ b, meaning R (.const b) = _ from OTerm.osem_const]

private theorem binary_at {R : Table} {x y : OTerm} {s r : Set Term}
    (hx : meaning R x = pack s) (hy : meaning R y = pack r) (op : OTerm) :
    meaning R (binary op x y) = ⨆ t ∈ s, ⨆ u ∈ r,
      meaning R (.app (.app op (.const (quote t))) (.const (quote u))) := by
  rw [binary, consume_at hx]
  refine iSup_congr fun t => iSup_congr fun _ => ?_
  exact (OTerm.osem_comp_apply _ _ _).trans (consume_at hy _)

/-- The semiset comparison pools positive answers, including at incomplete
tables. An empty input contributes no answer. -/
theorem compareCode_at {R : Table} {x y : OTerm} {s r : Set Term}
    (hx : meaning R x = pack s) (hy : meaning R y = pack r) :
    meaning R (compareCode x y) = verdict (∃ t ∈ s, ∃ u ∈ r, (t, u) ∈ R) := by
  classical
  rw [compareCode, binary_at hx hy]
  change (⨆ t ∈ s, ⨆ u ∈ r, meaning R (QLess.ask (quote t) (quote u))) = _
  simp only [QLess.meaning_ask_quote]
  by_cases h : ∃ t ∈ s, ∃ u ∈ r, (t, u) ∈ R
  · refine le_antisymm (iSup_le fun t => iSup_le fun _ => iSup_le fun u => iSup_le fun _ => ?_) ?_
    · rw [verdict, verdict, ite_eq_left h]
      split <;> first | exact le_rfl | exact Completion.embed_bot_le _
    · obtain ⟨t, ht, u, hu, htu⟩ := h
      refine le_iSup_of_le t (le_iSup_of_le ht (le_iSup_of_le u (le_iSup_of_le hu ?_)))
      simp [verdict, htu, show ∃ t ∈ s, ∃ u ∈ r, (t, u) ∈ R from ⟨t, ht, u, hu, htu⟩]
  · rw [verdict, ite_eq_right h, QLess.embed_bot]
    apply le_bot_iff.mp
    refine iSup_le fun t => iSup_le fun ht => iSup_le fun u => iSup_le fun hu => ?_
    exact (QLess.verdict_le_bot _).mpr fun htu => h ⟨t, ht, u, hu, htu⟩

namespace Index

variable {α β : Type} (g : Index α) {R S : Table} {i j : α}

/-- The logical view of a positive comparison fact keyed by two handles.
This can be stored as a fact about the existing curried comparison term. -/
def Hit (R : Table) (i j : α) : Prop :=
  ∃ t ∈ g.spellings i, ∃ u ∈ g.spellings j, (t, u) ∈ R

theorem compare_view {x y : OTerm} (hx : meaning R x = g.view i) (hy : meaning R y = g.view j) :
    meaning R (compareCode x y) = verdict (g.Hit R i j) := compareCode_at hx hy

theorem hit_mono {g' : Index β} {m : α → β} (hg : g.Extends g' m)
    (hr : R ⊆ S) (h : g.Hit R i j) : g'.Hit S (m i) (m j) := by
  obtain ⟨t, ht, u, hu, htu⟩ := h
  exact ⟨t, hg ht, u, hg hu, hr htu⟩

/-- Redirect positive facts in both argument positions. A merge with
no new spellings or rows creates exactly these consequences. -/
theorem hit_merge (g' : Index β) (m : α → β) (h : ∀ t, g'.lookup t = (g.lookup t).map m)
    (k l : β) : g'.Hit R k l ↔ ∃ i j, m i = k ∧ m j = l ∧ g.Hit R i j := by
  constructor
  · rintro ⟨t, ht, u, hu, htu⟩
    change g'.lookup t = some k at ht
    change g'.lookup u = some l at hu
    rw [h, Option.map_eq_some_iff] at ht hu
    obtain ⟨i, hi, hk⟩ := ht
    obtain ⟨j, hj, hl⟩ := hu
    exact ⟨i, j, hk, hl, t, hi, u, hj, htu⟩
  · rintro ⟨i, j, rfl, rfl, he⟩
    exact g.hit_mono (g' := g') (m := m) (fun t i ht => by rw [h, ht]; rfl) le_rfl he

/-- One row propagates independently along either E-class equality.
Only rows and lookups touching these two keys matter. -/
def Stable (R : Table) (i j : α) : Prop :=
  ∀ t ∈ g.spellings i, ∀ u ∈ g.spellings j, (t, u) ∈ R →
    (∀ v ∈ g.spellings i, (v, u) ∈ R) ∧ (∀ w ∈ g.spellings j, (t, w) ∈ R)

theorem stable_iff : g.Stable R i j ↔
    ∀ t ∈ g.spellings i, ∀ u ∈ g.spellings j, (t, u) ∈ R ↔ g.Hit R i j := by
  constructor
  · intro hs t ht u hu
    refine ⟨fun h => ⟨t, ht, u, hu, h⟩, ?_⟩
    rintro ⟨v, hv, w, hw, h⟩
    exact (hs t ht w hw ((hs v hv w hw h).1 t ht)).2 u hu
  · intro h t ht u hu htu
    have e := (h t ht u hu).mp htu
    exact ⟨fun v hv => (h v hv u hu).mpr e, fun w hw => (h t ht w hw).mpr e⟩

theorem hit_sound (hs : R ⊆ qlessTable) (h : g.Hit R i j) {t u : Term}
    (ht : g.lookup t = some i) (hu : g.lookup u = some j) : (t, u) ∈ qlessTable := by
  obtain ⟨v, hv, w, hw, he⟩ := h
  rw [QLess.mem_qlessTable, g.sound ht, QLess.sem_congr _ ((g.sound hu).trans (g.sound hw).symm)]
  have h' := (QLess.mem_qlessTable v w).mp (hs he)
  rwa [g.sound hv] at h'

/-- A fresh semantic step is stable even if the input table was incomplete. -/
theorem stable_step (R : Table) (i j : α) : g.Stable (QLess.step R) i j := by
  intro t ht u hu h
  change Completion.embed (Algebra.denote t) ≤ QLess.sem R u at h
  constructor
  · intro v hv
    change Completion.embed (Algebra.denote v) ≤ QLess.sem R u
    rwa [(g.sound hv).trans (g.sound ht).symm]
  · intro w hw
    change Completion.embed (Algebra.denote t) ≤ QLess.sem R w
    rwa [QLess.sem_congr R ((g.sound hw).trans (g.sound hu).symm)]

end Index

open ClosedLambda

/-- A sound singleton table can answer one spelling and miss an equal one. -/
theorem sound_not_stable :
    ∃ (g : Index Behavior) (R : Table), R ⊆ qlessTable ∧ ¬ g.Stable R ⊥ ⊥ := by
  let g : Index Behavior := ⟨fun t => some (Algebra.denote t), id, fun h => Option.some.inj h⟩
  let b := QLess.botTerm
  have hb : (Algebra.denote b : Behavior) = ⊥ := denote_termOf _
  have ht : b ∈ g.spellings ⊥ := congrArg some hb
  have hu : Term.app b b ∈ g.spellings ⊥ := by
    change some (app (Algebra.denote b) (Algebra.denote b)) = some ⊥
    rw [hb, bot_apply]
  refine ⟨g, {(b, b)}, Set.singleton_subset_iff.mpr ?_, fun h => ?_⟩
  · rw [QLess.mem_qlessTable, hb]
    exact Completion.embed_bot_le _
  · have he : (Term.app b b, b) = (b, b) := (h b ht b ht rfl).1 _ hu
    have := congrArg sizeOf (Prod.mk.inj he).1
    simp at this

private theorem applyRow_at (R : Table) (t u : Term) :
    meaning R (.app (.app applyRow (.const (quote t))) (.const (quote u))) =
      pack (neighbors R (.app t u)) := by
  rw [← expand_spec]
  apply OTerm.osem_eq_of_forall_interp
  intro o
  change app (app (Algebra.comp (app (Algebra.denote .b) (OTerm.interp o expand)) QAPP)
    (quote t)) (quote u) = _
  rw [Behavior.comp_apply]
  change app (Algebra.comp (OTerm.interp o expand) (app QAPP (quote t))) (quote u) = _
  rw [Behavior.comp_apply, QAPP_quote]
  rfl

/-- Exact guard for the application bound on represented partial names. -/
theorem qapp_at_le_iff {R : Table} {x y : OTerm} {s r : Set Term}
    (hx : meaning R x = pack s) (hy : meaning R y = pack r) (z : Set Term) :
    meaning R (qapp x y) ≤ pack z ↔
      ∀ t ∈ s, ∀ u ∈ r, neighbors R (.app t u) ⊆ z := by
  rw [qapp, binary_at hx hy]
  simp only [iSup_le_iff, applyRow_at, pack_le_iff]

namespace EGraph

variable {α : Type} (g : EGraph α) {value : α → Behavior} (h : g.Sound value)
    {i j k : α}

/-- The application lookup supplies all seeds. Only expansion can leave
the result E-class. Check each pair of reciprocal comparisons locally. -/
theorem qapp_view_le_iff {R : Table} {x y : OTerm}
    (hx : meaning R x = (g.index h).view i) (hy : meaning R y = (g.index h).view j)
    (hk : g.applyKey i j = some k) :
    meaning R (qapp x y) ≤ (g.index h).view k ↔
      ∀ t ∈ (g.index h).spellings i, ∀ u ∈ (g.index h).spellings j, ∀ v,
        (Term.app t u, Term.app .k v) ∈ R → (v, Term.app .k (.app t u)) ∈ R →
          g.lookup v = some k := by
  rw [Index.view, qapp_at_le_iff hx hy]
  constructor
  · exact fun h t ht u hu v hv hw => h t ht u hu (Or.inr ⟨hv, hw⟩)
  · rintro guard t ht u hu v (rfl | ⟨hv, hw⟩)
    · exact (g.lookup_app ht hu).trans hk
    · exact guard t ht u hu v hv hw

/-- A finite sound E-graph cannot store the entire saturated application
as a current view, even when it has the application entry. -/
theorem applyPacked_not_le_view [Finite α] {t u : Term}
    (ht : g.lookup t = some i) (hu : g.lookup u = some j) (k : α) :
    ¬ applyPacked ((g.index h).spellings i) ((g.index h).spellings j) ≤ (g.index h).view k := by
  intro he
  change t ∈ (g.index h).spellings i at ht
  change u ∈ (g.index h).spellings j at hu
  have hb : name (app (Algebra.denote t) (Algebra.denote u)) ≤ (g.index h).view k :=
    (iSup_le_iff.mp (iSup_le_iff.mp (iSup_le_iff.mp (iSup_le_iff.mp he t) ht) u) hu)
  obtain ⟨v, hv, hn⟩ := g.missing_spelling h (app (Algebra.denote t) (Algebra.denote u))
  have hl : g.lookup v = some k := (pack_le_iff _ _).mp hb hv
  simp [hn] at hl

/-- The code layer can reuse the existing application table. Its keys
need no interpretation as pure behaviors. -/
structure Comparison (α β : Type) where
  handle : α → β
  applyKey : β → β → Option β
  op : β
  success : β

variable {β : Type} (c : Comparison α β)

/-- Positive lookup for a curried operator on two unary handles. -/
def Comparison.passed (c : Comparison α β) (i j : α) : Prop :=
  (c.applyKey c.op (c.handle i) >>= fun f => c.applyKey f (c.handle j)) = some c.success

/-- Semantic interpretation of the existing entries on live spellings.
No table of pairs of spellings is required by the lookup. -/
def rows (g : EGraph α) (c : Comparison α β) : Table :=
  {p | ∃ i j, g.lookup p.1 = some i ∧ g.lookup p.2 = some j ∧ c.passed i j}

theorem row_iff {t u : Term} (ht : g.lookup t = some i) (hu : g.lookup u = some j) :
    (t, u) ∈ g.rows c ↔ c.passed i j := by
  simp [rows, ht, hu]

theorem stable_rows (i j : α) :
    (g.index h).Stable (g.rows c) i j := by
  intro t ht u hu he
  have hp := (g.row_iff c ht hu).mp he
  exact ⟨fun v hv => (g.row_iff c hv hu).mpr hp,
    fun w hw => (g.row_iff c ht hw).mpr hp⟩

/-- Two existing application lookups and one key equality suffice to
compute the whole partial comparison on two live represented views. -/
theorem compare_lookup {t u : Term} (ht : g.lookup t = some i) (hu : g.lookup u = some j)
    {x y : OTerm} (hx : meaning (g.rows c) x = (g.index h).view i)
    (hy : meaning (g.rows c) y = (g.index h).view j) :
    meaning (g.rows c) (compareCode x y) = verdict (c.passed i j) := by
  rw [Index.compare_view _ hx hy, ← (g.index h).stable_iff.mp
    (g.stable_rows h c i j) t ht u hu, g.row_iff c ht hu]

/-- To certify a positive entry it suffices to have one correct pair
of spellings. All other pairs follow from soundness of the E-classes. -/
theorem rows_sound (cert : ∀ i j, c.passed i j → (g.index h).Hit qlessTable i j) :
    g.rows c ⊆ qlessTable := by
  rintro ⟨t, u⟩ ⟨i, j, ht, hu, hp⟩
  exact (g.index h).hit_sound (Set.Subset.refl _) (cert i j hp) ht hu

end EGraph

end Hstar.Semiset
