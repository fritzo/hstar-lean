module

public import Hstar.Oracle.Ranking
public import Hstar.Oracle.ComputableOrdinal
public import Hstar.Oracle.QLessContinuity
public import Hstar.Oracle.TreeRules

/-! # Certifying recursive comparison queries with finite counter rules -/

@[expose] public section

namespace Hstar.Ranking

open QLess QLess.Trees Observation

variable {d : Nat} {rs : List (Rule d)} {order : List (Fin d)}

/-- A concrete call may have extra guards. A failing certificate on the
abstract rules alone says nothing about the concrete relation. -/
theorem transfer {α : Type} {child : α → α → Prop} (measure : α → State d)
    (cover : ∀ {i n}, child i n → Step rs (measure i) (measure n))
    (ok : check rs order = true) : WellFounded child :=
  Subrelation.wf (fun h => cover h) (InvImage.wf measure (sound ok))

/-- For an independently given trichotomous primitive recursive
relation, the certificate supplies the missing well-order proof. -/
theorem presentation {α : Type} [Primcodable α] {r : α → α → Prop}
    [Std.Trichotomous r] (hr : PrimrecRel r) (measure : α → State d)
    (cover : ∀ {i n}, r i n → Step rs (measure i) (measure n))
    (ok : check rs order = true) :
    ∃ _ : IsWellOrder α r, EffectiveHierarchy.Presented (Ordinal.type r) := by
  let hw : IsWellOrder α r := { wf := transfer measure cover ok }
  exact ⟨hw, α, inferInstance, r, hr, hw, rfl⟩

theorem certify {ι : Type} {child : ι → ι → Prop} (measure : ι → State d)
    (cover : ∀ {i n}, child i n → Step rs (measure i) (measure n))
    (ok : check rs order = true) (goal : ι → Term × Term) {R : Table} (hr : R ⊆ qlessTable)
    (derive : ∀ i, Follows (R ∪ goal '' {j | child j i}) (goal i)) (i : ι) :
    goal i ∈ qlessTable :=
  induction_rule (transfer measure cover ok) goal hr derive i

theorem query_of_check {edge : Behavior} {child : Nat → Nat → Prop}
    (he : ComputesChild edge child) (measure : Nat → State d)
    (cover : ∀ {i n}, child i n → Step rs (measure i) (measure n))
    (ok : check rs order = true) (n : Nat) : query edge n ∈ qlessTable :=
  (query_mem_qlessTable_iff he n).mpr ((transfer measure cover ok).apply n)

/-- Fixed arity left-to-right tuple coding by repeated unpairing. -/
def unpack : (d : Nat) → Nat → State d
  | 0, _ => fun i => i.elim0
  | d + 1, n => Fin.cases n.unpair.1 (unpack d n.unpair.2)

def pack : {d : Nat} → State d → Nat
  | 0, _ => 0
  | _ + 1, x => Nat.pair (x 0) (pack (fun i => x i.succ))

theorem unpack_pack (x : State d) : unpack d (pack x) = x := by
  induction d with
  | zero => exact funext fun i => i.elim0
  | succ d ih =>
    funext i
    cases i using Fin.cases <;> simp [pack, unpack, ih]

theorem unpack_pr (i : Fin d) : Primrec fun n => unpack d n i := by
  induction d with
  | zero => exact i.elim0
  | succ d ih =>
    cases i using Fin.cases with
    | zero => simpa [unpack] using Primrec.fst.comp Primrec.unpair
    | succ j => simpa [unpack] using (ih j).comp (Primrec.snd.comp Primrec.unpair)

def calls (rs : List (Rule d)) (i n : Nat) := Step rs (unpack d i) (unpack d n)

theorem calls_pr (rs : List (Rule d)) :
    PrimrecPred fun k : Nat => calls rs k.unpair.2 k.unpair.1 := by
  have triv : PrimrecPred fun _ : Nat => True :=
    (Primrec.eq.comp (Primrec.id (α := Nat)) Primrec.id).of_eq fun _ => by simp
  have one (r : Rule d) (is : List (Fin d)) : PrimrecPred fun k : Nat =>
      ∀ i ∈ is, (r i).holds (unpack d k.unpair.2 i) (unpack d k.unpair.1 i) := by
    induction is with
    | nil => exact triv.of_eq fun _ => by simp
    | cons i is ih =>
      have a := (unpack_pr i).comp (Primrec.snd.comp Primrec.unpair)
      have b := (unpack_pr i).comp (Primrec.fst.comp Primrec.unpair)
      have h : PrimrecPred fun k : Nat =>
          (r i).holds (unpack d k.unpair.2 i) (unpack d k.unpair.1 i) := by
        cases he : r i with
        | drop => exact Primrec.nat_lt.comp a b
        | weak => exact Primrec.nat_le.comp a b
        | free => exact triv
      exact (h.and ih).of_eq fun _ => by simp
  induction rs with
  | nil => exact triv.not.of_eq fun _ => by simp [calls, Step]
  | cons r rs ih =>
    exact ((one r (List.finRange d)).or ih).of_eq fun _ => by simp [calls, Step]

theorem realized (rs : List (Rule d)) : ∃ edge : Behavior, ComputesChild edge (calls rs) := by
  classical
  obtain ⟨c, hc⟩ := exists_computesChild (calls_pr rs).decide.to_comp
  exact ⟨c, by simpa using hc⟩

theorem unpack_acc {n : Nat} (h : Acc (calls rs) n) : Acc (Step rs) (unpack d n) := by
  induction h with
  | intro n _ ih =>
    apply Acc.intro
    intro y hy
    have hc : calls rs (pack y) n := by simpa [calls, unpack_pack] using hy
    simpa only [unpack_pack] using ih _ hc

def probe (rs : List (Rule d)) := pack (seed (schedule rs))

theorem probe_iff {edge : Behavior} (he : ComputesChild edge (calls rs)) :
    query edge (probe rs) ∈ qlessTable ↔ check rs (synthesize rs) = true := by
  refine ⟨fun h => ?_, fun h => query_of_check he (unpack d) (fun h => h) h _⟩
  have ha := unpack_acc ((query_mem_qlessTable_iff he _).mp h)
  rw [probe, unpack_pack] at ha
  by_contra! hn
  obtain ⟨hs, hn, hz⟩ := failure (rs := rs) (by simpa using hn)
  exact inaccessible hs.subset hn hz ha

theorem all_queries_iff {edge : Behavior} (he : ComputesChild edge (calls rs)) :
    (∀ n, query edge n ∈ qlessTable) ↔ check rs (synthesize rs) = true :=
  ⟨fun h => (probe_iff he).mp (h _), fun h => query_of_check he (unpack d) (fun h => h) h⟩

/-- When the child relation is exact, the selected request reduces
to the Boolean decision, including on rejected systems. -/
theorem probe_verdict {edge : Behavior} (he : ComputesChild edge (calls rs)) :
    meaning qlessTable (request edge (probe rs)) =
      verdict (check rs (synthesize rs) = true) := by
  rw [request, meaning_ask_quote]
  exact congrArg verdict (propext (probe_iff he))

namespace Countdown

open Change

def outer : Rule 2 := fun i => if i = 0 then drop else free
def inner : Rule 2 := fun i => if i = 0 then weak else drop
def rules := [outer, inner]

def pair (a b : Nat) : State 2 := fun i => if i = 0 then a else b

theorem certified : check rules (synthesize rules) = true := by decide

/-- A concrete deadline for the learning protocol, in lexicographic
order on pairs. The two components are both unbounded. -/
def before (i n : Nat) := i.unpair.1 < n.unpair.1 ∨
  (i.unpair.1 = n.unpair.1 ∧ i.unpair.2 < n.unpair.2)

theorem deadline : ∃ _ : IsWellOrder Nat before,
    EffectiveHierarchy.Presented (Ordinal.type before) := by
  have a := Primrec.fst.comp Primrec.unpair
  have b := Primrec.snd.comp Primrec.unpair
  have hr : PrimrecRel before :=
    (Primrec.nat_lt.comp (a.comp Primrec.fst) (a.comp Primrec.snd)).or
      ((Primrec.eq.comp (a.comp Primrec.fst) (a.comp Primrec.snd)).and
        (Primrec.nat_lt.comp (b.comp Primrec.fst) (b.comp Primrec.snd)))
  have tri : Std.Trichotomous before := by
    constructor
    intro i n hi hn
    unfold before at hi hn
    have he : i.unpair = n.unpair := Prod.ext (by omega) (by omega)
    simpa using congrArg (fun p => Nat.pair p.1 p.2) he
  refine presentation hr (fun n => pair n.unpair.1 n.unpair.2) ?_ certified
  intro i n h
  rcases h with h | ⟨ha, hb⟩
  · refine ⟨outer, by simp [rules], fun j => ?_⟩
    by_cases hj : j = 0 <;> simp [outer, pair, hj, Change.holds, h]
  · refine ⟨inner, by simp [rules], fun j => ?_⟩
    by_cases hj : j = 0 <;> simp [inner, pair, hj, Change.holds, ha, hb]

theorem reset (n : Nat) : calls rules (pack (pair 0 n)) (pack (pair 1 0)) := by
  rw [calls, unpack_pack, unpack_pack]
  refine ⟨outer, by simp [rules], fun i => ?_⟩
  by_cases h : i = 0 <;> simp [outer, pair, h, Change.holds]

theorem decrease (n : Nat) : calls rules (pack (pair 0 n)) (pack (pair 0 (n + 1))) := by
  rw [calls, unpack_pack, unpack_pack]
  refine ⟨inner, by simp [rules], fun i => ?_⟩
  by_cases h : i = 0 <;> simp [inner, pair, h, Change.holds]

/-- The reset at (1,0) permits arbitrarily long finite countdowns.
One checked priority list handles all of them. -/
theorem beyond_finite :
    ∃ edge : Behavior, ComputesChild edge (calls rules) ∧
      (∀ n, query edge n ∈ qlessTable) ∧
      query edge (pack (pair 1 0)) ∉ ⋃ k, round k := by
  obtain ⟨edge, he⟩ := realized rules
  refine ⟨edge, he, (all_queries_iff he).mpr certified, ?_⟩
  have late (n : Nat) : query edge (pack (pair 0 n)) ∉ round n := by
    induction n with
    | zero => simp [round]
    | succ n ih =>
      rw [round, query_mem_step_iff he]
      exact fun h => ih (h _ (decrease n))
  intro h
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
  have hn := round_mono (Nat.le_succ k) hk
  rw [round, query_mem_step_iff he] at hn
  exact late k (hn _ (reset k))

end Countdown

end Hstar.Ranking
