module

public import Mathlib.Computability.Primrec.List
public import Mathlib.SetTheory.Ordinal.Rank

/-! # A computable well-order above the rank of an accessible node -/

@[expose] public noncomputable section

namespace Hstar.EffectiveHierarchy

/-- The domain has a primitive recursive coding and the strict order is
primitive recursive on that domain. -/
def Presented (o : Ordinal.{0}) : Prop :=
  ∃ (α : Type) (_ : Primcodable α) (r : α → α → Prop), PrimrecRel r ∧
    ∃ _ : IsWellOrder α r, Ordinal.type r = o

namespace KB

open Encodable (encode)
variable {α : Type} [Primcodable α] [Inhabited α]

/-- Kleene–Brouwer order. Children precede their parent, siblings are
ordered by their numerical codes. -/
def Before (xs ys : List α) : Prop :=
  ∃ i ∈ List.range xs.length, xs.take i = ys.take i ∧
    (i = ys.length ∨ encode (xs.getD i default) < encode (ys.getD i default))

theorem before_primrec : PrimrecRel (Before (α := α)) := by
  let x : ℕ × (List α × List α) → List α := fun p => p.2.1
  let y : ℕ × (List α × List α) → List α := fun p => p.2.2
  have hx : Primrec x := Primrec.fst.comp Primrec.snd
  have hy : Primrec y := Primrec.snd.comp Primrec.snd
  have h : PrimrecRel (fun i (p : List α × List α) => p.1.take i = p.2.take i ∧
      (i = p.2.length ∨ encode (p.1.getD i default) < encode (p.2.getD i default))) :=
    (Primrec.eq.comp (Primrec.list_take.comp Primrec.fst hx)
      (Primrec.list_take.comp Primrec.fst hy)).and
    ((Primrec.eq.comp Primrec.fst (Primrec.list_length.comp hy)).or
      (Primrec.nat_lt.comp (Primrec.encode.comp ((Primrec.list_getD _).comp hx Primrec.fst))
        (Primrec.encode.comp ((Primrec.list_getD _).comp hy Primrec.fst))))
  exact h.exists_mem_list.comp (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst)) Primrec.id

theorem before_cons (x y : α) (xs ys : List α) :
    Before (x :: xs) (y :: ys) ↔ encode x < encode y ∨ x = y ∧ Before xs ys := by
  simp only [Before, List.mem_range, List.length_cons]
  constructor
  · rintro ⟨i, hi, he, ht⟩
    cases i with
    | zero => left; simpa using ht
    | succ i =>
      obtain ⟨hxy, htake⟩ := List.cons.inj he
      exact Or.inr ⟨hxy, i, Nat.lt_of_succ_lt_succ hi, htake, by simpa using ht⟩
  · rintro (h | ⟨rfl, i, hi, he, ht⟩)
    · exact ⟨0, by simp, rfl, Or.inr h⟩
    · exact ⟨i + 1, Nat.succ_lt_succ hi, by simp [he], by simpa using ht⟩

theorem longer (xs : List α) (x : α) : Before (xs ++ [x]) xs :=
  ⟨xs.length, List.mem_range.mpr (by simp), by simp, .inl rfl⟩

theorem tri (xs ys : List α) (h : ¬ Before xs ys) (k : ¬ Before ys xs) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => exact (k ⟨0, by simp, rfl, .inl rfl⟩).elim
  | cons x xs ih =>
    cases ys with
    | nil => exact (h ⟨0, by simp, rfl, .inl rfl⟩).elim
    | cons y ys =>
      rw [before_cons] at h k
      have e : x = y := Encodable.encode_injective
        (le_antisymm (not_lt.mp fun t => k (.inl t)) (not_lt.mp fun t => h (.inl t)))
      exact congrArg₂ List.cons e (ih ys (fun b => h (.inr ⟨e, b⟩)) (fun b => k (.inr ⟨e.symm, b⟩)))

variable (r : α → α → Prop)

def Path (a : α) (xs : List α) : Prop :=
  ∀ i ∈ List.range xs.length, r (xs.getD i default) ((a :: xs).getD i default)

theorem path_primrec (hr : PrimrecRel r) (a : α) : PrimrecPred (Path r a) := by
  have h : PrimrecRel (fun i (xs : List α) => r (xs.getD i default) ((a :: xs).getD i default)) :=
    hr.comp ((Primrec.list_getD _).comp Primrec.snd Primrec.fst)
      ((Primrec.list_getD _).comp (Primrec.list_cons.comp (Primrec.const a) Primrec.snd) Primrec.fst)
  exact h.forall_mem_list.comp (Primrec.list_range.comp Primrec.list_length) Primrec.id

omit [Primcodable α] in
theorem path_cons {a b : α} {xs : List α} : Path r a (b :: xs) ↔ r b a ∧ Path r b xs := by
  simp only [Path, List.mem_range, List.length_cons]
  refine ⟨fun h => ⟨h 0 (by omega), fun i hi => h (i+1) (by omega)⟩, ?_⟩
  rintro ⟨h, k⟩ (_ | i) hi
  · exact h
  · exact k i (by omega)

private theorem minimum {a : α} (ha : Acc r a) (s : Set (List α))
    (hs : s.Nonempty) (hv : ∀ xs ∈ s, Path r a xs) :
    ∃ xs ∈ s, ∀ ys ∈ s, ¬ Before ys xs := by
  classical
  induction ha generalizing s with
  | intro a _ ih =>
    by_cases h : ∃ n, ∃ b : α, encode b = n ∧ ∃ xs, b :: xs ∈ s
    · obtain ⟨b, hb, xs, hx⟩ := Nat.find_spec h
      obtain ⟨zs, hz, hmin⟩ := ih b ((path_cons r).mp (hv _ hx)).1
        {l | b :: l ∈ s} ⟨xs, hx⟩ (fun _ hl => ((path_cons r).mp (hv _ hl)).2)
      refine ⟨b :: zs, hz, ?_⟩
      rintro (_ | ⟨c, ys⟩) hy ht
      · simp [Before] at ht
      · rcases (before_cons _ _ _ _).mp ht with lt | ⟨rfl, e⟩
        · exact (not_lt.mpr (Nat.find_min' h ⟨c, rfl, ys, hy⟩)) (hb ▸ lt)
        · exact hmin ys hy e
    · have empty (xs : List α) (hx : xs ∈ s) : xs = [] := by
        cases xs with
        | nil => rfl
        | cons b xs => exact (h ⟨_, b, rfl, xs, hx⟩).elim
      obtain ⟨xs, hx⟩ := hs
      exact ⟨xs, hx, fun ys hy => by simp [empty ys hy, Before]⟩

def order (a : α) (p q : Subtype (Path r a)) : Prop := Before p.val q.val

theorem wellOrder {a : α} (ha : Acc r a) : IsWellOrder _ (order r a) where
  trichotomous p q h k := Subtype.ext (tri p.val q.val h k)
  wf := by
    apply WellFounded.wellFounded_iff_has_min.mpr
    intro s hs
    obtain ⟨_, ⟨p, hp, rfl⟩, hm⟩ := minimum r ha (Subtype.val '' s) (hs.image _)
      (by rintro _ ⟨p, _, rfl⟩; exact p.property)
    exact ⟨p, hp, fun q hq => hm q.val ⟨q, hq, rfl⟩⟩

theorem rank_le {a b : α} [IsWellOrder _ (order r a)] (hb : Acc r b)
    (xs : List α) (h : ∀ l, Path r b l → Path r a (xs ++ l)) (hx : Path r a xs) :
    hb.rank ≤ Ordinal.typein (order r a) ⟨xs, hx⟩ := by
  induction hb generalizing xs with
  | intro b f ih =>
    rw [Acc.rank_eq]
    apply Ordinal.iSup_le
    intro c
    apply Order.succ_le_iff.mpr
    have ext (l) (hl : Path r c.val l) : Path r a (xs ++ [c.val] ++ l) := by
      rw [List.append_assoc]
      exact h _ ((path_cons r).mpr ⟨c.property, hl⟩)
    have hc : Path r a (xs ++ [c.val]) :=
      h _ ((path_cons r).mpr ⟨c.property, by simp [Path]⟩)
    exact (ih c.val c.property _ ext hc).trans_lt
      ((Ordinal.typein_lt_typein _).mpr (longer xs c.val))

end KB

/-- No well-foundedness assumption away from the given root is needed. -/
theorem exists_presented_gt_rank {α : Type} [Primcodable α] [Inhabited α]
    {r : α → α → Prop} (hr : PrimrecRel r) {a : α} (ha : Acc r a) :
    ∃ o : Ordinal.{0}, Presented o ∧ ha.rank < o := by
  classical
  let := KB.wellOrder r ha
  let := Primcodable.subtype (KB.path_primrec r hr a)
  have hv := Primrec.subtype_val (hp := KB.path_primrec r hr a)
  have hp : PrimrecRel (KB.order r a) :=
    KB.before_primrec.comp (hv.comp Primrec.fst) (hv.comp Primrec.snd)
  refine ⟨_, ⟨_, _, _, hp, inferInstance, rfl⟩, ?_⟩
  exact (KB.rank_le r (a := a) ha [] (fun _ h => h) (by simp [KB.Path])).trans_lt
    (Ordinal.typein_lt_type _ _)

end Hstar.EffectiveHierarchy
