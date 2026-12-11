module

public import Hstar.Oracle.ArithmeticWitness

/-! # Effective well-founded-tree normal form

For a numerical formula with a sequence parameter, a branch supplies
both the sequence and witnesses for the numerical quantifiers. A finite
prefix is accepted when every check whose input is available succeeds.
-/

@[expose] public noncomputable section

namespace Hstar.EffectiveHierarchy

private def available (reads : List Nat) (size : Nat) : Prop := ∀ j ∈ reads, j < size

private instance (reads : List Nat) (size : Nat) : Decidable (available reads size) :=
  inferInstanceAs (Decidable (∀ j ∈ reads, j < size))

private theorem primrec_available : PrimrecRel available :=
  Primrec.nat_lt.forall_mem_list

private def checkPrefix (c : LocalTest) (p : List Nat × Nat) : Bool :=
  if available (c.reads p.2) p.1.length then c.eval (fun j => p.1.getD j 0) p.2 else true

private theorem primrec_checkPrefix (c : LocalTest) : Primrec (checkPrefix c) :=
  Primrec.ite (primrec_available.comp (c.primrec_reads.comp Primrec.snd)
    (Primrec.list_length.comp Primrec.fst))
    (c.primrec_run.comp (Primrec.snd.pair (Primrec.list_map (c.primrec_reads.comp Primrec.snd)
      ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)))
    (Primrec.const true)

/-- The first `p.length` checks may inspect only available entries of the
given prefix. Checks requiring more entries are deferred. -/
def acceptsPrefix (c : LocalTest) (n : Nat) (p : List Nat) : Prop :=
  ∀ i ∈ List.range p.length,
    (if ∀ j ∈ c.reads (Nat.pair n i), j < p.length then
      c.eval (fun j => p.getD j 0) (Nat.pair n i) else true) = true

instance (c : LocalTest) (n : Nat) (p : List Nat) : Decidable (acceptsPrefix c n p) :=
  inferInstanceAs (Decidable (∀ i ∈ List.range p.length,
    (if ∀ j ∈ c.reads (Nat.pair n i), j < p.length then
      c.eval (fun j => p.getD j 0) (Nat.pair n i) else true) = true))

theorem primrec_acceptsPrefix (c : LocalTest) :
    PrimrecPred (fun p : Nat × List Nat => acceptsPrefix c p.1 p.2) := by
  have hi : Primrec fun p : Nat × (Nat × List Nat) => Nat.pair p.2.1 p.1 :=
    Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd) Primrec.fst
  have h : PrimrecRel (fun i (p : Nat × List Nat) =>
      checkPrefix c (p.2, Nat.pair p.1 i) = true) :=
    (Primrec.eq.comp ((primrec_checkPrefix c).comp ((Primrec.snd.comp Primrec.snd).pair hi))
      (Primrec.const _))
  exact h.forall_mem_list.comp (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd)) Primrec.id

/-- A child extends its parent's prefix by one number and passes the
checks that have enough data. The numerical input is constant on a branch. -/
def child (c : LocalTest) (p q : Nat × List Nat) : Prop :=
  p.1 = q.1 ∧ p.2.length = q.2.length + 1 ∧ p.2.take q.2.length = q.2 ∧ acceptsPrefix c p.1 p.2

instance (c : LocalTest) (p q : Nat × List Nat) : Decidable (child c p q) :=
  inferInstanceAs (Decidable
    (p.1 = q.1 ∧ p.2.length = q.2.length + 1 ∧ p.2.take q.2.length = q.2 ∧ acceptsPrefix c p.1 p.2))

theorem primrec_child (c : LocalTest) : PrimrecRel (child c) := by
  have hf := Primrec.fst.comp (Primrec.fst : Primrec (Prod.fst : (Nat × List Nat) × (Nat × List Nat) → _))
  have hg := Primrec.fst.comp (Primrec.snd : Primrec (Prod.snd : (Nat × List Nat) × (Nat × List Nat) → _))
  have hl := Primrec.snd.comp (Primrec.fst : Primrec (Prod.fst : (Nat × List Nat) × (Nat × List Nat) → _))
  have hr := Primrec.snd.comp (Primrec.snd : Primrec (Prod.snd : (Nat × List Nat) × (Nat × List Nat) → _))
  have hlen := Primrec.list_length.comp hr
  exact ((Primrec.eq.comp hf hg).and
    ((Primrec.eq.comp (Primrec.list_length.comp hl) (Primrec.succ.comp hlen)).and
    ((Primrec.eq.comp (Primrec.list_take.comp hlen hl) hr).and
    ((primrec_acceptsPrefix c).comp Primrec.fst))))

private def sequencePrefix (w : Nat → Nat) (n : Nat) : List Nat := List.ofFn fun i : Fin n => w i

private theorem prefix_length (w : Nat → Nat) (n : Nat) : (sequencePrefix w n).length = n :=
  List.length_ofFn

private theorem prefix_take (w : Nat → Nat) (n : Nat) : (sequencePrefix w (n + 1)).take n = sequencePrefix w n := by
  rw [sequencePrefix, List.ofFn_succ']
  have hh : (List.ofFn (fun i : Fin n => w (i.castSucc : Fin (n + 1)))).length = n :=
    List.length_ofFn
  rw [List.concat_eq_append, List.take_append_of_le_length hh.ge, List.take_of_length_le hh.le]
  rfl

private theorem getD_prefix (w : Nat → Nat) {i n : Nat} (h : i < n) :
    (sequencePrefix w n).getD i 0 = w i := by
  have hb : i < (sequencePrefix w n).length := (prefix_length w n).symm ▸ h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]
  simp only [Option.getD_some, sequencePrefix, List.getElem_ofFn]

private theorem eval_eq_of_agree (c : LocalTest) (n : Nat) {u v : Nat → Nat}
    (h : ∀ j ∈ c.reads n, u j = v j) : c.eval u n = c.eval v n := by
  unfold LocalTest.eval
  rw [List.map_congr_left h]

private theorem exists_branch_of_witness {c : LocalTest} {n : Nat} {w : Nat → Nat}
    (h : ∀ i, c.eval w (Nat.pair n i) = true) :
    ∃ f : Nat → Nat × List Nat, f 0 = (n, []) ∧ ∀ i, child c (f (i + 1)) (f i) := by
  refine ⟨fun i => (n, sequencePrefix w i), rfl, fun i => ?_⟩
  refine ⟨rfl, by simp only [prefix_length], by simp only [prefix_length, prefix_take], ?_⟩
  intro j _
  split_ifs with ha
  · rw [eval_eq_of_agree c _ fun a hm => getD_prefix w
      ((prefix_length w (i + 1)) ▸ ha a hm)]
    exact h j
  · rfl

private theorem prefix_coherent {f : Nat → List Nat}
    (hf : ∀ i, (f (i + 1)).take (f i).length = f i) (hlen : ∀ i, (f i).length = i)
    {i j : Nat} (h : i ≤ j) : (f j).take i = f i := by
  induction j, h using Nat.le_induction with
  | base => simpa only [hlen] using (List.take_length (l := f i))
  | succ j h ih =>
    have ht := hf j
    rw [hlen] at ht
    rw [← ih, ← ht, List.take_take, min_eq_left h]

private theorem exists_witness_of_branch {c : LocalTest} {n : Nat} {f : Nat → Nat × List Nat}
    (h0 : f 0 = (n, [])) (h : ∀ i, child c (f (i + 1)) (f i)) :
    ∃ w : Nat → Nat, ∀ i, c.eval w (Nat.pair n i) = true := by
  have hn (i : Nat) : (f i).1 = n := by
    induction i with
    | zero => rw [h0]
    | succ i hi => exact (h i).1.trans hi
  have hl (i : Nat) : (f i).2.length = i := by
    induction i with
    | zero => rw [h0]; rfl
    | succ i hi => rw [(h i).2.1, hi]
  let w : Nat → Nat := fun j => (f (j + 1)).2.getD j 0
  have hw (k j : Nat) (hj : j < k) : (f k).2.getD j 0 = w j := by
    have ht := prefix_coherent (f := fun i => (f i).2) (fun i => (h i).2.2.1) hl (show j + 1 ≤ k by omega)
    change (f k).2.take (j + 1) = (f (j + 1)).2 at ht
    have ha : j < ((f k).2.take (j + 1)).length := by rw [ht, hl]; omega
    have hb : j < (f k).2.length := by rwa [hl]
    simp only [w, ← ht, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb,
      List.getElem?_eq_getElem ha, List.getElem_take, Option.getD_some]
  refine ⟨w, fun i => ?_⟩
  let k := max i ((c.reads (Nat.pair n i)).foldr max 0)
  have hk : acceptsPrefix c n (f (k + 1)).2 := (hn (k + 1)) ▸ (h k).2.2.2
  have hi : i ∈ List.range (f (k + 1)).2.length := by
    rw [hl, List.mem_range]
    exact Nat.lt_succ_of_le (le_max_left _ _)
  have ha : ∀ j ∈ c.reads (Nat.pair n i), j < (f (k + 1)).2.length := by
    intro j hj
    rw [hl]
    have hmax : ∀ (l : List Nat) j, j ∈ l → j ≤ l.foldr max 0 := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hm
        · exact le_max_left _ _
        · exact (ih _ hm).trans (le_max_right _ _)
    exact Nat.lt_succ_of_le ((hmax _ _ hj).trans (le_max_right _ _))
  have hc := hk i hi
  rw [ite_eq_left ha] at hc
  rwa [eval_eq_of_agree c _ fun j hj => hw (k + 1) j (hl (k + 1) ▸ ha j hj)] at hc

theorem not_acc_child_iff (c : LocalTest) (n : Nat) :
    ¬ Acc (child c) (n, []) ↔ ∃ w : Nat → Nat, ∀ i, c.eval w (Nat.pair n i) = true := by
  rw [not_acc_iff_exists_descending_chain]
  exact ⟨fun ⟨f, h0, h⟩ => exists_witness_of_branch h0 h,
    fun ⟨_, h⟩ => exists_branch_of_witness h⟩

/-- Decode numerical vertices as a parameter and a prefix. -/
def decodeVertex (n : Nat) : Nat × List Nat :=
  (Encodable.decode n).getD (0, [])

theorem primrec_decodeVertex : Primrec decodeVertex :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const _)

/-- The Boolean edge test in parent-child order, on a single paired
numerical input. -/
def edge (c : LocalTest) (p : Nat) : Bool :=
  decide (child c (decodeVertex p.unpair.2) (decodeVertex p.unpair.1))

theorem primrec_edge (c : LocalTest) : Primrec (edge c) :=
  ((primrec_child c).comp (primrec_decodeVertex.comp (Primrec.snd.comp Primrec.unpair))
    (primrec_decodeVertex.comp (Primrec.fst.comp Primrec.unpair))).decide

def root (n : Nat) : Nat := Encodable.encode (n, ([] : List Nat))

theorem primrec_root : Primrec root :=
  Primrec.encode.comp (Primrec.id.pair (Primrec.const _))

private theorem edge_iff (c : LocalTest) (i j : Nat) :
    edge c (Nat.pair j i) = true ↔ child c (decodeVertex i) (decodeVertex j) := by
  simp [edge]

theorem not_acc_edge_iff (c : LocalTest) (n : Nat) :
    ¬ Acc (fun i j => edge c (Nat.pair j i) = true) (root n) ↔
      ∃ w : Nat → Nat, ∀ i, c.eval w (Nat.pair n i) = true := by
  rw [← not_acc_child_iff, not_acc_iff_exists_descending_chain, not_acc_iff_exists_descending_chain]
  constructor
  · rintro ⟨f, h0, h⟩
    refine ⟨fun i => decodeVertex (f i), ?_, fun i => (edge_iff c _ _).mp (h i)⟩
    simp [h0, root, decodeVertex]
  · rintro ⟨f, h0, h⟩
    refine ⟨fun i => Encodable.encode (f i), congrArg Encodable.encode h0, fun i => ?_⟩
    apply (edge_iff c _ _).mpr
    simpa only [decodeVertex, Encodable.encodek, Option.getD_some] using h i

/-- A lightface coanalytic predicate, in numerical arithmetic with a
universal sequence quantifier. -/
def Coanalytic (P : Nat → Prop) : Prop :=
  ∃ p : Formula, ∀ n, P n ↔ ∀ x : Nat → Nat, p.holds x n

private def normalizeAddress (p : Nat × Nat) : Nat :=
  Nat.pair (if p.2.unpair.1 = 0 then 0 else 1) p.2.unpair.2

private theorem primrec_normalizeAddress : Primrec normalizeAddress :=
  have h := Primrec.unpair.comp (Primrec.snd : Primrec (Prod.snd : Nat × Nat → Nat))
  Primrec₂.natPair.comp
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp h) (Primrec.const 0))
      (Primrec.const 0) (Primrec.const 1)) (Primrec.snd.comp h)

/-- Compute the child relation and the root of the tree for a universal
sequence quantifier using the arithmetic matrix. -/
theorem Coanalytic.has_computable_accessibility {P : Nat → Prop} (h : Coanalytic P) :
    ∃ e : Nat → Bool, ∃ r : Nat → Nat, Primrec e ∧ Primrec r ∧
      ∀ n, P n ↔ Acc (fun i j => e (Nat.pair j i) = true) (r n) := by
  classical
  obtain ⟨p, hp⟩ := h
  obtain ⟨c, hc⟩ := p.certified.2
  let test := c.reindex id normalizeAddress Primrec.id primrec_normalizeAddress
  refine ⟨edge test, root, primrec_edge test, primrec_root, fun n => ?_⟩
  rw [hp, ← not_not (a := Acc _ _), not_acc_edge_iff]
  constructor
  · rintro h ⟨w, hw⟩
    let x : Nat → Nat := fun i => w (Nat.pair 0 i)
    let v : Nat → Nat := fun i => w (Nat.pair 1 i)
    have ha (k j : Nat) : w (normalizeAddress (k, j)) = combine x v j := by
      by_cases h : j.unpair.1 = 0 <;> simp [normalizeAddress, combine, x, v, h]
    have he (i : Nat) : c.eval (combine x v) (Nat.pair n i) = true := by
      simpa only [test, LocalTest.eval_reindex, id_eq, ha] using hw i
    exact ((hc x n).mpr ⟨v, he⟩) (h x)
  · intro h x
    by_contra hn
    obtain ⟨w, hw⟩ := (hc x n).mp hn
    refine h ⟨combine x w, fun i => ?_⟩
    have ha (k j : Nat) : combine x w (normalizeAddress (k, j)) = combine x w j := by
      by_cases h : j.unpair.1 = 0 <;> simp [normalizeAddress, combine, h]
    simpa only [test, LocalTest.eval_reindex, id_eq, ha] using hw i

end Hstar.EffectiveHierarchy
