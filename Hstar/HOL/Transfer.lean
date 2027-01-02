module

public import Hstar.HOL.Calculus
public import Hstar.HOL.Representation
public import Hstar.Projection.Transfer

/-! # Forward transfer of higher-order logic

One universally quantified choice graph serves all the types mentioned in
a sequent. The graph is required to select from their nonempty subsets.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.HOL
open Hstar.Membership Projection.CIC Sets
variable {n m : ℕ} {M : Model} {Γ : Context n} {H : List (Tm n)} {p : Tm n}

namespace Closing

def vars : Ty → List ℕ
  | .var i => [i]
  | .bool | .ind => []
  | .arr a b => vars a ++ vars b

def carrier (σ : ℕ → Exp m) : Ty → Exp m
  | .var i => σ i
  | .bool => .prop
  | .ind => .data .nat .nil
  | .arr a b => .pi (carrier σ a) (carrier σ b).wk

theorem carrier_run {σ : ℕ → Exp m} {ρ : Val M} {w : Env M m} (a : Ty)
    (h : ∀ i ∈ vars a, (σ i).run M w = ρ i) :
    (carrier σ a).run M w = a.denote ρ := by
  induction a with
  | var i => exact h i (.head _)
  | arr a b i j =>
    exact congrArg₂ (arr M) (i fun k t => h k (List.mem_append_left _ t))
      (j fun k t => h k (List.mem_append_right _ t))
  | _ => rfl

def covers (c a : Exp m) : Test m :=
  .all ((Test.all ((Exp.mem (.var 0) (.var 1)).imp (Exp.mem (.var 0) a.wk.wk))).imp
    ((Test.ex (Exp.mem (.var 0) (.var 1))).imp (Exp.mem (.app c.wk (.var 0)) (.var 0))))

def candidates (a p : Exp m) : Exp m :=
  let test := (Exp.mem (.var 0) a.wk).conj
    ((Test.ex ((Exp.mem (.var 0) a.wk.wk).conj
      (Exp.mem .nil (.app p.wk.wk (.var 0))))).imp (Exp.mem .nil (.app p.wk (.var 0))))
  test.collect.aliasOf (fun M w => pool M (a.run M w) (p.run M w)) (by
    intro M w
    rw [Test.collect_run]
    rfl)

def slot (σ : ℕ → Exp m) (c : Exp m) : Tm.Slot → Exp m
  | .carrier a => carrier σ a
  | .epsilon a =>
    .lam (.pi (carrier σ a) .prop) (.app c.wk (candidates (carrier σ a).wk (.var 0)))

def typeOf : Tm.Slot → Ty
  | .carrier a | .epsilon a => a

def guard (σ : ℕ → Exp m) (c : Exp m) : Tm.Slot → Test m
  | .carrier _ => .valid
  | .epsilon a => covers c (carrier σ a)

def every {B : Type} (l : List B) (f : B → Test m) : Test m :=
  l.foldr (fun b t => (f b).conj t) .valid

theorem every_iff {B : Type} (l : List B) (f : B → Test m) (w : Env M m) :
    (every l f).run M w ↔ ∀ b ∈ l, (f b).run M w := by
  induction l with
  | nil => simp [every,Test.valid]
  | cons b l ih =>
    simp only [List.mem_cons,forall_eq_or_imp]
    exact and_congr Iff.rfl ih

def used (H : List (Tm n)) (p : Tm n) := (p :: H).flatMap Tm.slots

def params (Γ : Context n) (H : List (Tm n)) (p : Tm n) :=
  ((List.finRange n).flatMap (vars ∘ Γ) ++ (used H p).flatMap (vars ∘ typeOf)).eraseDups

abbrev size (n : ℕ) (l : List ℕ) := n + l.length + 1

def termVar (l : List ℕ) (i : Fin n) : Fin (size n l) := (Fin.castAdd l.length i).succ

def param (n : ℕ) (l : List ℕ) (j : ℕ) : Exp (size n l) :=
  if h : l.idxOf j < l.length then .var (Fin.natAdd n ⟨_,h⟩).succ else .prop

def body (Γ : Context n) (H : List (Tm n)) (p : Tm n) (l : List ℕ) : Test (size n l) :=
  let σ := param n l
  let test := fun t : Tm n => Exp.mem .nil (t.emit (termVar l) (slot σ (.var 0)))
  (every l fun j => Test.ex (Exp.mem (.var 0) (σ j).wk)).imp
    ((every (used H p) (guard σ (.var 0))).imp
      ((every (List.finRange n) fun i => Exp.mem (.var (termVar l i)) (carrier σ (Γ i))).imp
        ((every H test).imp (test p))))

open Classical in
/-- Outside the finite guard the proof can use the model's default selector.
The extension depends only on the carrier, even after type substitution. -/
def valuation {l : List ℕ} (w : Env M (size n l)) : Val M where
  carrier i := (param n l i).run M w
  graph a := if Covers M (w 0) a then w 0 else Sets.selector M a
  covers a := by
    split
    · assumption
    exact selects M

theorem good {l : List ℕ} (w : Env M (size n l))
    (h : ∀ i ∈ l, InhabitedSet M ((param n l i).run M w)) : Good (valuation w) := by
  intro i
  by_cases k : i ∈ l
  · exact h i k
  change InhabitedSet M ((param n l i).run M w)
  rw [param,dite_eq_right (mt List.idxOf_lt_length_iff.mp k)]
  exact ⟨_,M.proof_type True⟩

theorem read {l : List ℕ} (w : Env M (size n l)) (s : Tm.Slot)
    (k : (guard (param n l) (.var 0) s).run M w) :
    (slot (param n l) (.var 0) s).run M w = s.read (valuation w) := by
  have e (a) : (carrier (param n l) a).run M w = Ty.denote (valuation w) a :=
    carrier_run a fun _ _ => rfl
  cases s with
  | carrier a => exact e a
  | epsilon a =>
    change Covers M (w 0) ((carrier (param n l) a).run M w) at k
    change choiceWith M (w 0) ((carrier (param n l) a).run M w) =
      (valuation w).choice (a.denote (valuation w))
    rw [Val.choice,← e a]
    dsimp only [valuation]
    rw [ite_eq_left @k]

end Closing

open Closing

def statement (Γ : Context n) (H : List (Tm n)) (p : Tm n) : Sentence :=
  close (body Γ H p (params Γ H p)).code

theorem Derives.closed (d : Derives Γ H p) (M : Model) : holds M.e (statement Γ H p) := by
  rw [statement,close_iff]
  intro w
  apply (Test.spec ..).mpr
  let l := params Γ H p
  let σ := param n l
  let c := slot σ (.var 0)
  let ρ := valuation w
  simp only [body,Test.imp,every_iff]
  intro h k g u
  have f : Fits Γ ρ (w ∘ termVar l) := by
    intro i
    rw [← carrier_run (σ := σ) (w := w) (Γ i) (fun _ _ => rfl : ∀ j ∈ vars (Γ i),
      (σ j).run M w = ρ j)]
    exact g i (List.mem_finRange _)
  have r (q : Tm n) (e : q ∈ p :: H) (s) (j : s ∈ q.slots) : (c s).run M w = s.read ρ :=
    Closing.read w s (k s (List.mem_flatMap.mpr ⟨q,e,j⟩))
  refine (Test.spec ..).mp (d.formula (termVar l) c w (good w h) f ?_ (r _ (.head _)))
  intro q i
  have b : M.e M.nil ((q.emit (termVar l) c).run M w) := u q i
  rw [Tm.emit_run _ _ _ ρ _ (r _ (.tail _ i))] at b
  exact b

/-- The closed formula tests every original valuation, including the default
global choice. In particular none of the guards can make a false goal true
at a well-typed counterexample. -/
theorem recover {σ : ℕ → M.A} {v : Env M n}
    (t : holds M.e (statement Γ H p)) (h : Good (standard M σ))
    (g : Fits Γ (standard M σ) v) (k : Assume H (standard M σ) v) :
    p.Holds (standard M σ) v := by
  let ρ := standard M σ
  let l := params Γ H p
  let u := fun i : Fin l.length => σ (l.get i)
  obtain ⟨c,j⟩ := common M ((used H p).map (fun s => (typeOf s).denote ρ))
  let w : Env M (size n l) := push c (Fin.append v u)
  have r (i) (a : i ∈ l) : (param n l i).run M w = ρ i := by
    have b := List.idxOf_lt_length_iff.mpr a
    rw [param,dite_eq_left b]
    change Fin.append v u (Fin.natAdd n ⟨_,b⟩) = σ i
    rw [Fin.append_right]
    exact congrArg σ (List.getElem_idxOf b)
  have e (s) (i : s ∈ used H p) :
      (Closing.carrier (param n l) (typeOf s)).run M w = (typeOf s).denote ρ := by
    apply carrier_run
    intro b a
    exact r _ (List.mem_eraseDups.mpr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨s,i,a⟩)))
  have f (s) (i : s ∈ used H p) :=
    j _ (List.mem_map_of_mem (f := fun s => (typeOf s).denote ρ) i) ((typeOf s).inhabited h)
  have read (q : Tm n) (i : q ∈ p :: H) :
      (q.emit (termVar l) (slot (param n l) (.var 0))).run M w = q.run ρ v := by
    have eq : w ∘ termVar l = v := funext fun b => Fin.append_left v u b
    rw [Tm.emit_run _ _ _ ρ,eq]
    intro s a
    have b : s ∈ used H p := List.mem_flatMap.mpr ⟨q,i,a⟩
    cases s with
    | carrier => exact e _ b
    | epsilon => exact (congrArg (choiceWith M c) (e _ b)).trans (f _ b).2
  rw [statement,close_iff] at t
  have a := (Test.spec ..).mp (t w)
  simp only [body,Test.imp,every_iff] at a
  have b : M.e M.nil ((p.emit (termVar l) (slot (param n l) (.var 0))).run M w) := by
    apply a
    · intro i m
      change InhabitedSet M ((param n l i).run M w)
      rw [r i m]
      exact h i
    · intro s m
      cases s with
      | carrier => trivial
      | epsilon d =>
        change Covers M c ((Closing.carrier (param n l) d).run M w)
        rw [show (Closing.carrier (param n l) d).run M w = d.denote ρ from e _ m]
        exact (f _ m).1
    · intro i m
      change M.e (Fin.append v u (Fin.castAdd l.length i)) ((Closing.carrier (param n l) (Γ i)).run M w)
      have b (y) (z : y ∈ vars (Γ i)) := r y
        (List.mem_eraseDups.mpr (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,m,z⟩)))
      rw [Fin.append_left,carrier_run (Γ i) b]
      exact g i
    · intro q m
      change M.e M.nil ((q.emit (termVar l) (slot (param n l) (.var 0))).run M w)
      rw [read q (.tail _ m)]
      exact k q m
  rw [read p (.head _)] at b
  exact b

open Projection Projection.Representation Reflection Work
open Reflection.FirstOrder (concrete)
open DataTerms (value)
open Hstar.Pomagma.CompletedWorkZ2Ext

def modelTerm := FirstOrder.Key.term linked

theorem named : Z2VALID (value modelTerm) :=
  Handoff.from_query linked ((FirstOrder.Key.valid _).mpr linked_true)

theorem applied (x : Completion) : Unified.Separated (app (value modelTerm) x) :=
  Handoff.valid_applied named x

theorem bounds : Unified.Separated (value modelTerm) := (applied (value .k)).before

theorem eliminate (q : Completion) : Z2SEQ (value modelTerm) q ↔ Z2VALID q :=
  ⟨fun h => z2_seq_mp h named,z2_seq_weaken named.1⟩

theorem exportEq (x y : Completion) :
    Z2SEQ (value modelTerm) (Shallow.Basis.concrete.atom x y) ↔ x = y :=
  (eliminate _).trans ((compatible (.atom x y)).symm.trans (equal_iff x y))

/-- The finite packed term depends only on the sequent. -/
def target (Γ : Context n) (H : List (Tm n)) (p : Tm n) :=
  FirstOrder.Key.term (FirstOrder.Applying.conclusion (statement Γ H p))

theorem introduce {q : FirstOrder.Form 0}
    (h : ∀ {A : Type} [Nonempty A] (o : FirstOrder.Ops A), linked.true o → q.true o) :
    Proves bundle (truth (FirstOrder.Key.term q)) := by
  have t := (FirstOrder.Key.derive_iff (Arithmetic.core_in linked) q).mpr
    (FirstOrder.derive (Arithmetic.core_in linked) (Arithmetic.fact linked) h)
  have k : Unified.exchange.map Schema.Clause.family ⊆ bundle := fun _ m => List.mem_append_right _ m
  apply Proves.fire (k (.head _)) (fun _ => FirstOrder.Key.term q)
  exact fun _ i => (List.mem_singleton.mp i).symm ▸ t

open scoped Algebra in
private theorem projectMeet {p q : FirstOrder.Form 0}
    (h : ∀ {A : Type} [Nonempty A] (o : FirstOrder.Ops A),
      linked.true o → (p.meet q).true o) :
    Proves bundle (truth (Work.lhs (FirstOrder.Key.term (p.meet q)))) ∧
    Proves bundle (truth (Work.rhs (FirstOrder.Key.term (p.meet q)))) := by
  have a := introduce (q := p) (fun o i => (h o i).1)
  have b := introduce (q := q) (fun o i => (h o i).2)
  refine ⟨.yes a (.symm ?_),.yes b (.symm ?_)⟩ <;>
    apply equations (Arithmetic.core_in linked) <;> apply Delta.red.beta <;>
    apply Audit.open_base.ext <;> intro x
  · rw [Work.lhs,Audit.compose]
    change Algebra.denote Formal.first ⬝ (Algebra.denote FirstOrder.Key.pair ⬝
      Algebra.denote (FirstOrder.Key.term p) ⬝ Algebra.denote (FirstOrder.Key.term q) ⬝ x) = _
    rw [FirstOrder.Key.pair_at,Audit.pushed,Audit.fst_at]
  rw [Work.rhs,Audit.compose]
  change Algebra.denote Formal.second ⬝ (Algebra.denote FirstOrder.Key.pair ⬝
    Algebra.denote (FirstOrder.Key.term p) ⬝ Algebra.denote (FirstOrder.Key.term q) ⬝ x) = _
  rw [FirstOrder.Key.pair_at,Audit.pushed,Audit.snd_at]

/-- The two closed projections are consequences in the original bundle. -/
theorem projectionProofs :
    Proves bundle (truth (Work.lhs modelTerm)) ∧ Proves bundle (truth (Work.rhs modelTerm)) :=
  projectMeet fun _ i => i

open Hstar.Pomagma.CompletedWorkZ2 (ZHD ZTL)

theorem projections :
    Z2VALID (comp ZHD (value modelTerm)) ∧ Z2VALID (comp ZTL (value modelTerm)) := by
  have i := flat_valid_to_ext ((Projection.validity _).mp (projectionProofs.1.sound certified))
  have j := flat_valid_to_ext ((Projection.validity _).mp (projectionProofs.2.sound certified))
  rw [Work.lhs,DataTerms.value_comp,Formal.first,DataTerms.value_app] at i
  rw [Work.rhs,DataTerms.value_comp,Formal.second,DataTerms.value_app] at j
  exact ⟨i,j⟩

theorem Derives.transfer (d : Derives Γ H p) : Proves bundle (truth (target Γ H p)) := by
  apply introduce
  intro A _ o i
  obtain ⟨_,z,j,_⟩ := (linked_iff o).mp i
  exact (FirstOrder.Applying.conclusion_iff o _).mpr
    ⟨(FirstOrder.Applying.premise_iff o).mpr ⟨z,j⟩,fun _ w => d.closed (model w)⟩

theorem Derives.inherited (d : Derives Γ H p) :
    Proves Representation.bundle (truth (target Γ H p)) := inheritProof d.transfer

theorem Derives.binary (d : Derives Γ H p) : Z2SEQ (value modelTerm) (value (target Γ H p)) :=
  (eliminate _).mpr (flat_valid_to_ext ((validity _).mp (d.transfer.sound certified)))

theorem packed_iff (q : FirstOrder.Form 0) :
    Z2VALID (value (FirstOrder.Key.term q)) ↔ q.true concrete := by
  have e : value (FirstOrder.Key.term q) = value q.term :=
    ((equations (List.Subset.refl (core true)) (FirstOrder.Key.conversion q)) :
      Proves (core true) (.eq _ _)).sound (core_certified _)
  have f : Flat.Form (value (FirstOrder.Key.term q)) := e.symm ▸ (q.meaning Fin.elim0).1
  rw [← compatible f,← FirstOrder.Key.valid,FirstOrder.Key.query,proof_iff,Projection.validity]

theorem invalid : ¬ Z2VALID (value (target Fin.elim0 [] (.bot : Tm 0))) := by
  intro h
  obtain ⟨i,j⟩ := (FirstOrder.Applying.conclusion_iff concrete _).mp ((packed_iff _).mp h)
  obtain ⟨z,w⟩ := (FirstOrder.Applying.premise_iff _).mp i
  let M := model w
  let ρ := standard M (fun _ => M.prop)
  have ne : Good ρ := fun _ => ⟨_,M.proof_type True⟩
  exact Tm.not_bot ρ Fin.elim0 (recover (j z w) ne (fun i => i.elim0) (by intro q e; cases e))

theorem underivable : ¬ Proves bundle (truth (target Fin.elim0 [] (.bot : Tm 0))) :=
  fun h => invalid (flat_valid_to_ext ((validity _).mp (h.sound certified)))

namespace Examples
theorem choice_transfer : Proves bundle (truth (target Fin.elim0 [] selected)) := checked.transfer

theorem fixed_transfer : Proves bundle (truth (target predicateCtx [hit] fixedSet)) :=
  fixedSet_checked.transfer

theorem infinity_transfer : Proves bundle (truth (target Fin.elim0 [] (.infinity : Tm 0))) :=
  Derives.infinityAx.transfer
end Examples

end Hstar.Observation.Completion.HOL
