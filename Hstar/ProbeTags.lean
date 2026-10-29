module

public import Hstar.TypeClashes

/-! Full finite arrow types with distinct Boolean-path leaf names. -/

@[expose] public section

namespace Hstar

def ProbeType.full : Nat → List Bool → ProbeType (List Bool)
  | 0, p => .atom p
  | h + 1, p => .arrow (full h (p ++ [false])) (full h (p ++ [true]))

theorem ProbeType.full_arity (h : Nat) (p : List Bool) : (full h p).arity = h := by
  induction h generalizing p with
  | zero => rfl
  | succ h ih => simp only [full, arity, ih]

theorem ProbeType.full_resultAtom (h : Nat) (p : List Bool) :
    (full h p).resultAtom = p ++ List.replicate h true := by
  induction h generalizing p with
  | zero => simp only [full, resultAtom, List.replicate_zero, List.append_nil]
  | succ h ih =>
    simp only [full, resultAtom, ih, List.append_assoc, List.singleton_append,
      List.replicate_succ]

structure TypeTag where
  height : Nat
  path : List Bool
  deriving Repr, DecidableEq

def TypeTag.type (t : TypeTag) : ProbeType (List Bool) := .full t.height t.path
def TypeTag.leaf (t : TypeTag) : List Bool := t.path ++ List.replicate t.height true

def TypeTag.right (t : TypeTag) : TypeTag := ⟨t.height - 1, t.path ++ [true]⟩
def TypeTag.left (t : TypeTag) : TypeTag := ⟨t.height - 1, t.path ++ [false]⟩

theorem TypeTag.type_arrow (t : TypeTag) (h : 0 < t.height) :
    t.type = .arrow t.left.type t.right.type := by
  rcases t with ⟨height, path⟩
  cases height with
  | zero => cases h
  | succ height => rfl

theorem TypeTag.arity_type (t : TypeTag) : t.type.arity = t.height :=
  ProbeType.full_arity _ _

theorem TypeTag.resultAtom_type (t : TypeTag) : t.type.resultAtom = t.leaf :=
  ProbeType.full_resultAtom _ _

theorem TypeTag.fingerprint_injective (t u : TypeTag)
    (h : t.type.arity = u.type.arity ∧ t.type.resultAtom = u.type.resultAtom) : t = u := by
  rcases t with ⟨a, p⟩
  rcases u with ⟨b, q⟩
  simp only [TypeTag.type, ProbeType.full_arity, ProbeType.full_resultAtom] at h
  obtain ⟨hab, hpq⟩ := h
  subst b
  exact congrArg (TypeTag.mk a) (List.append_cancel_right hpq)

theorem TypeTag.clash_of_ne (t u : TypeTag) (h : t ≠ u) :
    Observation.Behavior.TypeClash t.type u.type :=
  Observation.Behavior.typeClash_of_fingerprint_ne _ _ (fun he => h (t.fingerprint_injective u he))

theorem TypeTag.leaf_right (t : TypeTag) (h : 0 < t.height) : t.right.leaf = t.leaf := by
  rcases t with ⟨height, path⟩
  cases height with
  | zero => cases h
  | succ height =>
    simp only [right, leaf, Nat.add_sub_cancel, List.append_assoc,
      List.singleton_append, List.replicate_succ]

theorem TypeTag.path_prefix_leaf (t : TypeTag) : t.path <+: t.leaf := List.prefix_append _ _

def TypeTag.drop (t : TypeTag) : Nat → TypeTag
  | 0 => t
  | k + 1 => t.right.drop k

def TypeTag.domain (t : TypeTag) (k : Nat) : TypeTag := (t.drop k).left

theorem TypeTag.drop_right (t : TypeTag) (k : Nat) :
    (t.drop k).right = t.drop (k + 1) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => exact ih t.right

theorem TypeTag.height_drop (t : TypeTag) (k : Nat) : (t.drop k).height = t.height - k := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [drop, ih]
    simp only [right]
    omega

theorem TypeTag.path_drop (t : TypeTag) (k : Nat) :
    (t.drop k).path = t.path ++ List.replicate k true := by
  induction k generalizing t with
  | zero => exact (List.append_nil _).symm
  | succ k ih =>
    rw [drop, ih]
    simp only [right, List.append_assoc, List.singleton_append, List.replicate_succ]

theorem TypeTag.leaf_drop (t : TypeTag) (k : Nat) (h : k ≤ t.height) :
    (t.drop k).leaf = t.leaf := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [drop, ih]
    · exact t.leaf_right (by omega)
    · simp only [right]
      omega

theorem TypeTag.height_domain (t : TypeTag) (k : Nat) :
    (t.domain k).height = t.height - k - 1 := by
  simp only [domain, left, height_drop]

theorem TypeTag.path_domain (t : TypeTag) (k : Nat) :
    (t.domain k).path = t.path ++ List.replicate k true ++ [false] := by
  simp only [domain, left, path_drop]

private theorem branch_not_prefix (i j : Nat) (xs : List Bool) (hij : i ≠ j) :
    ¬ (List.replicate i true ++ [false] <+: List.replicate j true ++ false :: xs) := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact False.elim (hij rfl)
    | succ j => simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
        List.cons_append, List.cons_prefix_cons, Bool.false_eq_true, false_and, not_false_eq_true]
  | succ i ih =>
    cases j with
    | zero => simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
        List.cons_append, List.cons_prefix_cons, Bool.true_eq_false, false_and, not_false_eq_true]
    | succ j =>
      simp only [List.replicate_succ, List.cons_append, List.prefix_cons_inj]
      exact ih j (fun h => hij (congrArg Nat.succ h))

theorem TypeTag.domain_regions_disjoint (t : TypeTag) (i j : Nat) (hij : i ≠ j)
    (xs : List Bool) : ¬ ((t.domain i).path <+: (t.domain j).path ++ xs) := by
  simp only [path_domain, List.append_assoc, List.singleton_append, List.prefix_append_right_inj]
  exact branch_not_prefix i j xs hij

theorem TypeTag.domain_not_prefix_leaf (t : TypeTag) (i : Nat) (hi : i < t.height) :
    ¬ ((t.domain i).path <+: t.leaf) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hi
  rw [path_domain, leaf, hk]
  have hr : List.replicate (i + k + 1) true =
      List.replicate i true ++ true :: List.replicate k true := by
    rw [show i + k + 1 = i + (k + 1) by omega, ← List.replicate_append_replicate, List.replicate_succ]
  rw [hr]
  simp only [List.append_assoc]
  rw [List.prefix_append_right_inj, List.prefix_append_right_inj]
  simp only [List.cons_prefix_cons, Bool.false_eq_true, false_and, not_false_eq_true]

theorem TypeTag.path_prefix_domain (t : TypeTag) (i : Nat) : t.path <+: (t.domain i).path := by
  rw [path_domain, List.append_assoc]
  exact List.prefix_append _ _

namespace Observation.Behavior

def tagRetractArgs (ρ : List Bool → PairData) (t : TypeTag) : List Behavior → List Behavior
  | [] => []
  | x :: xs => app (probePair ρ t.left.type).1 x :: tagRetractArgs ρ t.right xs

theorem tagRetractArgs_length (ρ : List Bool → PairData) (t : TypeTag) (xs : List Behavior) :
    (tagRetractArgs ρ t xs).length = xs.length := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih => exact congrArg Nat.succ (ih t.right)

theorem tag_section_applyList (ρ : List Bool → PairData) (t : TypeTag)
    (f : Behavior) (xs : List Behavior) (h : xs.length ≤ t.height) :
    applyList (app (probePair ρ t.type).2 f) xs =
      app (probePair ρ (t.drop xs.length).type).2 (applyList f (tagRetractArgs ρ t xs)) := by
  induction xs generalizing t f with
  | nil => rfl
  | cons x xs ih =>
    have ht : 0 < t.height := by simp only [List.length_cons] at h; omega
    rw [applyList, t.type_arrow ht, probe_section_at]
    have hb : xs.length ≤ t.right.height := by simp only [List.length_cons, TypeTag.right] at *; omega
    rw [ih t.right _ hb]
    rfl

theorem tagRetractArgs_append (ρ : List Bool → PairData) (t : TypeTag)
    (xs ys : List Behavior) :
    tagRetractArgs ρ t (xs ++ ys) =
      tagRetractArgs ρ t xs ++ tagRetractArgs ρ (t.drop xs.length) ys := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    change app (probePair ρ t.left.type).1 x :: tagRetractArgs ρ t.right (xs ++ ys) = _
    rw [ih]
    rfl

theorem tagRetractArgs_split (ρ : List Bool → PairData) (t : TypeTag)
    (xs ys : List Behavior) (x : Behavior) :
    tagRetractArgs ρ t (xs ++ x :: ys) = tagRetractArgs ρ t xs ++
      app (probePair ρ (t.domain xs.length).type).1 x ::
        tagRetractArgs ρ ((t.drop xs.length).right) ys := by
  rw [tagRetractArgs_append]
  rfl

end Observation.Behavior

end Hstar
