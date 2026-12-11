module

public import Mathlib.Computability.Primrec.List

/-! # Finite checks for arithmetical predicates

A numerical formula may query an arbitrary sequence of natural numbers.
A witness sequence supplies the choices made at existential quantifiers.
Universal quantifiers use disjoint sections of the same witness. The two
directions are compiled together so negation can interchange them.
-/

@[expose] public noncomputable section

namespace Hstar.EffectiveHierarchy

/-- A test reads a finite list of positions determined by its numerical
input, then decides using the values at those positions. -/
structure LocalTest where
  reads : Nat → List Nat
  run : Nat × List Nat → Bool
  primrec_reads : Primrec reads
  primrec_run : Primrec run

namespace LocalTest

def eval (c : LocalTest) (x : Nat → Nat) (n : Nat) : Bool :=
  c.run (n, (c.reads n).map x)

def negate (c : LocalTest) : LocalTest where
  reads := c.reads
  run p := !(c.run p)
  primrec_reads := c.primrec_reads
  primrec_run := Primrec.not.comp c.primrec_run

/-- Change the numerical input and the positions the test reads. -/
def reindex (c : LocalTest) (input : Nat → Nat) (addr : Nat × Nat → Nat)
    (hi : Primrec input) (ha : Primrec addr) : LocalTest where
  reads n := (c.reads (input n)).map fun j => addr (n, j)
  run p := c.run (input p.1, p.2)
  primrec_reads := Primrec.list_map (c.primrec_reads.comp hi) ha.to₂
  primrec_run := c.primrec_run.comp ((hi.comp Primrec.fst).pair Primrec.snd)

theorem eval_reindex (c : LocalTest) (input : Nat → Nat) (addr : Nat × Nat → Nat)
    (hi : Primrec input) (ha : Primrec addr) (x : Nat → Nat) (n : Nat) :
    (c.reindex input addr hi ha).eval x n =
      c.eval (fun j => x (addr (n, j))) (input n) := by
  simp only [reindex, eval, List.map_map, Function.comp_def]

/-- Require the test only when a condition on one additional reading holds. -/
def guard (c : LocalTest) (slot : Nat) (enabled : Nat × Nat → Bool)
    (he : Primrec enabled) : LocalTest where
  reads n := slot :: c.reads n
  run p := !(enabled (p.1, p.2.getD 0 0)) || c.run (p.1, p.2.tail)
  primrec_reads := Primrec.list_cons.comp (Primrec.const slot) c.primrec_reads
  primrec_run := Primrec.or.comp
    (Primrec.not.comp (he.comp (Primrec.fst.pair
      ((Primrec.list_getD 0).comp Primrec.snd (Primrec.const 0)))))
    (c.primrec_run.comp (Primrec.fst.pair (Primrec.list_tail.comp Primrec.snd)))

theorem eval_guard (c : LocalTest) (slot : Nat) (enabled : Nat × Nat → Bool)
    (he : Primrec enabled) (x : Nat → Nat) (n : Nat) :
    (c.guard slot enabled he).eval x n = (!(enabled (n, x slot)) || c.eval x n) := rfl

/-- Use one of two tests according to a condition on the numerical input. -/
def branch (p : Nat → Prop) [DecidablePred p] (hp : PrimrecPred p) (a b : LocalTest) : LocalTest where
  reads n := if p n then a.reads n else b.reads n
  run q := if p q.1 then a.run q else b.run q
  primrec_reads := Primrec.ite hp a.primrec_reads b.primrec_reads
  primrec_run := Primrec.ite (hp.comp Primrec.fst) a.primrec_run b.primrec_run

theorem eval_branch (p : Nat → Prop) [DecidablePred p] (hp : PrimrecPred p) (a b : LocalTest)
    (x : Nat → Nat) (n : Nat) :
    (branch p hp a b).eval x n = if p n then a.eval x n else b.eval x n := by
  by_cases h : p n <;> simp [branch, eval, h]

end LocalTest

/-- A formula with number quantifiers and finite queries to a sequence.
At a quantifier, the body receives the old input and the quantified number
as a pair of natural numbers. -/
inductive Formula where
  | atom (c : LocalTest)
  | neg (p : Formula)
  | conj (p q : Formula)
  | all (p : Formula)
  | ex (p : Formula)

def Formula.holds (x : Nat → Nat) (n : Nat) : Formula → Prop
  | .atom c => c.eval x n = true
  | .neg p => ¬ p.holds x n
  | .conj p q => p.holds x n ∧ q.holds x n
  | .all p => ∀ k, p.holds x (Nat.pair n k)
  | .ex p => ∃ k, p.holds x (Nat.pair n k)

/-- Positions with tag zero read the original sequence. The remaining
positions read a witness for the numerical quantifiers. -/
def combine (x w : Nat → Nat) (a : Nat) : Nat :=
  if a.unpair.1 = 0 then x a.unpair.2 else w a.unpair.2

@[simp] theorem combine_input (x w : Nat → Nat) (i : Nat) : combine x w (Nat.pair 0 i) = x i := by
  simp [combine]

@[simp] theorem combine_witness (x w : Nat → Nat) (i : Nat) : combine x w (Nat.pair 1 i) = w i := by
  simp [combine]

/-- A local test certifies a predicate if one witness passes every
numbered constraint. -/
def Certified (p : (Nat → Nat) → Nat → Prop) : Prop :=
  ∃ c : LocalTest, ∀ x n, p x n ↔ ∃ w : Nat → Nat, ∀ i, c.eval (combine x w) (Nat.pair n i) = true

private theorem Certified.atom (c : LocalTest) : Certified fun x n => c.eval x n = true := by
  refine ⟨c.reindex (fun n => n.unpair.1) (fun p => Nat.pair 0 p.2)
    (Primrec.fst.comp Primrec.unpair) (Primrec₂.natPair.comp (Primrec.const _) Primrec.snd), ?_⟩
  intro x n
  simp only [LocalTest.eval_reindex, Nat.unpair_pair, combine_input]
  exact ⟨fun h => ⟨fun _ => 0, fun _ => h⟩, fun ⟨_, h⟩ => h 0⟩

private def childInput (i : Nat) : Nat :=
  Nat.pair (Nat.pair i.unpair.1 i.unpair.2.unpair.1) i.unpair.2.unpair.2

private theorem exists_pair (n : Nat) : ∃ a b, Nat.pair a b = n :=
  ⟨n.unpair.1, n.unpair.2, Nat.pair_unpair n⟩

private theorem primrec_childInput : Primrec childInput :=
  have h := Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)
  Primrec₂.natPair.comp (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair) (Primrec.fst.comp h))
    (Primrec.snd.comp h)

private def allAddress (p : Nat × Nat) : Nat :=
  if p.2.unpair.1 = 0 then p.2 else Nat.pair 1 (Nat.pair p.1.unpair.2.unpair.1 p.2.unpair.2)

private theorem primrec_allAddress : Primrec allAddress := by
  have hj : Primrec fun p : Nat × Nat => p.2.unpair := Primrec.unpair.comp Primrec.snd
  have hi : Primrec fun p : Nat × Nat => p.1.unpair.2.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)))
  exact Primrec.ite (Primrec.eq.comp (Primrec.fst.comp hj) (Primrec.const _)) Primrec.snd
    (Primrec₂.natPair.comp (Primrec.const _) (Primrec₂.natPair.comp hi (Primrec.snd.comp hj)))

private theorem combine_allAddress (x w : Nat → Nat) (n k i j : Nat) :
    combine x w (allAddress (Nat.pair n (Nat.pair k i), j)) =
      combine x (fun a => w (Nat.pair k a)) j := by
  by_cases h : j.unpair.1 = 0
  · simp [allAddress, combine, h]
  · simp [allAddress, h, combine]

theorem Certified.all {p : (Nat → Nat) → Nat → Prop} (hp : Certified p) :
    Certified fun x n => ∀ k, p x (Nat.pair n k) := by
  classical
  obtain ⟨c, hc⟩ := hp
  refine ⟨c.reindex childInput allAddress primrec_childInput primrec_allAddress, ?_⟩
  intro x n
  have hcheck (w : Nat → Nat) (k i : Nat) :
      (c.reindex childInput allAddress primrec_childInput primrec_allAddress).eval
        (combine x w) (Nat.pair n (Nat.pair k i)) =
      c.eval (combine x (fun a => w (Nat.pair k a))) (Nat.pair (Nat.pair n k) i) := by
    rw [LocalTest.eval_reindex]
    simp only [childInput, Nat.unpair_pair, combine_allAddress]
  constructor
  · intro h
    choose w hw using fun k => (hc x (Nat.pair n k)).mp (h k)
    refine ⟨fun a => w a.unpair.1 a.unpair.2, fun i => ?_⟩
    obtain ⟨k, j, rfl⟩ := exists_pair i
    rw [hcheck]
    simpa only [Nat.unpair_pair] using hw k j
  · rintro ⟨w, hw⟩ k
    exact (hc _ _).mpr ⟨fun a => w (Nat.pair k a), fun i => (hcheck w k i).symm ▸ hw (Nat.pair k i)⟩

private def exAddress (p : Nat × Nat) : Nat :=
  if p.2.unpair.1 = 0 then p.2 else Nat.pair 1 (p.2.unpair.2 + 1)

private theorem primrec_exAddress : Primrec exAddress :=
  have h := Primrec.unpair.comp (Primrec.snd : Primrec (Prod.snd : Nat × Nat → Nat))
  Primrec.ite (Primrec.eq.comp (Primrec.fst.comp h) (Primrec.const _)) Primrec.snd
    (Primrec₂.natPair.comp (Primrec.const _) (Primrec.succ.comp (Primrec.snd.comp h)))

private theorem combine_exAddress (x w : Nat → Nat) (n j : Nat) :
    combine x w (exAddress (n, j)) = combine x (fun a => w (a + 1)) j := by
  by_cases h : j.unpair.1 = 0
  · simp [exAddress, combine, h]
  · simp [exAddress, h, combine]

private def selected (p : Nat × Nat) : Bool := p.1.unpair.2.unpair.1 == p.2

private theorem primrec_selected : Primrec selected :=
  Primrec.beq.comp (Primrec.fst.comp (Primrec.unpair.comp
    (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)))) Primrec.snd

theorem Certified.ex {p : (Nat → Nat) → Nat → Prop} (hp : Certified p) :
    Certified fun x n => ∃ k, p x (Nat.pair n k) := by
  obtain ⟨c, hc⟩ := hp
  let d := (c.reindex childInput exAddress primrec_childInput primrec_exAddress).guard
    (Nat.pair 1 0) selected primrec_selected
  refine ⟨d, fun x n => ?_⟩
  have hcheck (w : Nat → Nat) (k i : Nat) :
      d.eval (combine x w) (Nat.pair n (Nat.pair k i)) =
      (!(k == w 0) || c.eval (combine x (fun a => w (a + 1))) (Nat.pair (Nat.pair n k) i)) := by
    simp only [d, LocalTest.eval_guard, selected, combine_witness, Nat.unpair_pair, LocalTest.eval_reindex,
      childInput, combine_exAddress]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨w, hw⟩ := (hc x _).mp hk
    refine ⟨fun a => if a = 0 then k else w (a - 1), fun i => ?_⟩
    obtain ⟨j, i, rfl⟩ := exists_pair i
    rw [hcheck]
    by_cases hj : j = k
    · subst j
      simpa only [ite_true, beq_self_eq_true, Bool.not_true, Bool.false_or, Nat.add_one_ne_zero,
        ite_false, Nat.add_sub_cancel] using hw i
    · simp [hj]
  · rintro ⟨w, hw⟩
    refine ⟨w 0, (hc _ _).mpr ⟨fun a => w (a + 1), fun i => ?_⟩⟩
    simpa only [hcheck, beq_self_eq_true, Bool.not_true, Bool.false_or] using hw (Nat.pair (w 0) i)

private theorem Certified.chooseTest {p q : (Nat → Nat) → Nat → Prop}
    (hp : Certified p) (hq : Certified q) :
    Certified fun x n => if n.unpair.2 = 0 then p x n.unpair.1 else q x n.unpair.1 := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  have hi : Primrec (fun i : Nat => Nat.pair i.unpair.1.unpair.1 i.unpair.2) :=
    Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
      (Primrec.snd.comp Primrec.unpair)
  have hcond : PrimrecPred (fun i : Nat => i.unpair.1.unpair.2 = 0) :=
    Primrec.eq.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
      (Primrec.const _)
  let a' := a.reindex _ Prod.snd hi Primrec.snd
  let b' := b.reindex _ Prod.snd hi Primrec.snd
  refine ⟨LocalTest.branch _ hcond a' b', ?_⟩
  intro x n
  by_cases h : n.unpair.2 = 0
  · simpa only [h, ite_true, LocalTest.eval_branch, Nat.unpair_pair, a', LocalTest.eval_reindex]
      using ha x n.unpair.1
  · simpa only [h, ite_false, LocalTest.eval_branch, Nat.unpair_pair, b', LocalTest.eval_reindex]
      using hb x n.unpair.1

theorem Certified.and {p q : (Nat → Nat) → Nat → Prop} (hp : Certified p) (hq : Certified q) :
    Certified fun x n => p x n ∧ q x n := by
  obtain ⟨c, hc⟩ := (hp.chooseTest hq).all
  refine ⟨c, fun x n => ?_⟩
  rw [← hc]
  simp only [Nat.unpair_pair]
  exact ⟨fun ⟨ha, hb⟩ k => by split_ifs <;> assumption,
    fun h => ⟨by simpa only [ite_true] using h 0, by simpa only [Nat.one_ne_zero, ite_false] using h 1⟩⟩

theorem Certified.or {p q : (Nat → Nat) → Nat → Prop} (hp : Certified p) (hq : Certified q) :
    Certified fun x n => p x n ∨ q x n := by
  obtain ⟨c, hc⟩ := (hp.chooseTest hq).ex
  refine ⟨c, fun x n => ?_⟩
  rw [← hc]
  simp only [Nat.unpair_pair]
  constructor
  · rintro (hp | hq)
    · exact ⟨0, by simpa only [ite_true] using hp⟩
    · exact ⟨1, by simpa only [Nat.one_ne_zero, ite_false] using hq⟩
  · rintro ⟨k, h⟩
    split_ifs at h with hk
    · exact Or.inl h
    · exact Or.inr h

/-- Both a formula and its negation have finite checks on an existential
witness sequence, uniformly in the numerical input and the oracle. -/
theorem Formula.certified (p : Formula) :
    (Certified fun x n => p.holds x n) ∧ (Certified fun x n => ¬ p.holds x n) := by
  classical
  induction p with
  | atom c =>
      refine ⟨Certified.atom c, ?_⟩
      obtain ⟨d, hd⟩ := Certified.atom c.negate
      exact ⟨d, fun x n => by simpa [Formula.holds, LocalTest.negate, LocalTest.eval] using hd x n⟩
  | neg p ih =>
      refine ⟨ih.2, ?_⟩
      simpa only [Formula.holds, not_not] using ih.1
  | conj p q ihp ihq =>
      refine ⟨ihp.1.and ihq.1, ?_⟩
      simpa only [Formula.holds, not_and_or] using ihp.2.or ihq.2
  | all p ih =>
      refine ⟨ih.1.all, ?_⟩
      simpa only [Formula.holds, not_forall] using ih.2.ex
  | ex p ih =>
      refine ⟨ih.1.ex, ?_⟩
      simpa only [Formula.holds, not_exists] using ih.2.all

end Hstar.EffectiveHierarchy
