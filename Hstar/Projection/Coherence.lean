module

public import Hstar.Projection.Logic
public import Hstar.Projection.Translation
public import Hstar.Oracle.LevelPower
import Hstar.Oracle.UniverseGraph
import Hstar.Oracle.CompletedOrder

/-! # Interpreting generated equations by predicates at nested levels

At a larger level the named predicates on the smaller level separate points.
This supplies an impredicative interpretation of equality and quantification
over predicates without assuming that every external subset has a name.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Projection.Unified
open Hstar.Membership Hstar.Membership.Hierarchy Hstar.Membership.Relations
open Reflection Work FirstOrder FirstOrder.Applying
open Indexed (Named single)
open DataTerms (value)
variable {A : Type} {e : Rel A} {ok : Rel A → Prop} {U V : A}

/-- Equality defined by substitution into every proposition on a type. -/
def Leibniz {α : Type*} (x y : α) := ∀ P : α → Prop, P x → P y

theorem leibniz_iff {α : Type*} (x y : α) : Leibniz x y ↔ x = y :=
  ⟨fun h => h (x = ·) rfl,by rintro rfl _ h; exact h⟩

def respects (e : Rel A) (U V x y : A) :=
  ∀ p, e p V → (∀ z, e z p → e z U) → e x p → e y p

def singleton (h : SelectionLaws e ok) (x : Part e U) : Predicates e ok U :=
  ⟨(x = ·),_,h.converse (h.point x.val),same fun _ _ => Subtype.val_inj⟩

theorem restricted (s : Cover e ok V) (h : SelectionLaws e ok) (i : e U V)
    (x y : Part e U) :
    respects e U V x.val y.val ↔ ∀ p : Predicates e ok U, p.val x → p.val y := by
  constructor
  · intro j p a
    let b := s.correspondence h i p
    exact (s.power_iff h i p y).mp (j _ b.property.1 b.property.2 ((s.power_iff h i p x).mpr a))
  intro j p v t
  let b : Subsets e U V := ⟨p,v,t⟩
  let q := (s.correspondence h i).symm b
  have k (w : Part e U) : e w.val p ↔ q.val w := by
    have m := s.power_iff h i q w
    rw [show s.correspondence h i q = b from Equiv.apply_symm_apply _ _] at m
    exact m
  exact fun a => (k y).mpr (j q ((k x).mp a))

theorem substitution (s : Cover e ok V) (h : SelectionLaws e ok) (i : e U V)
    (x y : Part e U) : respects e U V x.val y.val ↔ Leibniz x y := by
  rw [restricted s h i,leibniz_iff]
  exact ⟨fun k => k (singleton h x) rfl,by rintro rfl _ a; exact a⟩

/-- The indices, newest first, are predicate, right, left, inner,
outer and the family of levels. The subset test binds one more variable. -/
def law : Indexed.Rule 1 :=
  .all (.imp (.mem 0 1) (.all (.imp (.mem 0 2) (.imp (.mem 0 1)
    (.all (.imp (.mem 0 1) (.all (.imp (.mem 0 2)
      (.iff (.all (.imp (.mem 0 4) (.imp (.all (.imp (.mem 0 1) (.mem 0 4)))
        (.imp (.mem 2 0) (.mem 1 0))))) (.eq 1 0))))))))))

theorem law_iff (e : Rel A) (t : A → Rel A) (v : Fin 1 → A) :
    law.trueAt e t v ↔ ∀ V, e V (v 0) → ∀ U, e U (v 0) → e U V →
      ∀ x, e x U → ∀ y, e y U → (respects e U V x y ↔ x = y) := by
  simp only [law,Indexed.Rule.true_iff,Indexed.Rule.true_imp,Indexed.Rule.trueAt]
  rfl

theorem law_of {t : A → Rel A} (v : Fin 1 → A)
    (g : Hierarchy.Scales e (Named t) (fun x => e x (v 0))) : law.trueAt e t v := by
  apply (law_iff ..).mpr
  intro V hv U _ i x hx y hy
  rw [substitution (g.cover hv) g.ambient i (⟨x,hx⟩ : Part e U) ⟨y,hy⟩,leibniz_iff]
  exact Subtype.ext_iff

/-- A conclusion in the same family of eight levels, retaining the path witness. -/
def assertion (p : Indexed.Rule 1) : Form 0 :=
  ((conditions Scales.basic).meet (compile (.ex (.meet (Indexed.Graded.test false)
    (.meet (.ex (.ofFormula (path 7 0))) p))))).ex

theorem introduceWithPath (p : Indexed.Rule 1)
    (d : ∀ {A : Type} {e : Rel A} {t : A → Rel A} (v : Fin 1 → A),
      Hierarchy.Scales e (Named t) (fun x => e x (v 0)) →
      (∃ x, Trail e (fun y => e y (v 0)) 7 x) → p.trueAt e t v) :
    Proves bundle (truth (Key.term (assertion p))) := by
  apply transfer
  intro A _ o h
  rw [premise,Scales.premise,Form.true,Form.holds_ex] at h
  obtain ⟨z,w⟩ := h
  have j : (Scales.acceptsAt 7).holds o (single z) := w.1
  rw [Scales.acceptsAt,Form.holds,conditions_iff,compile_closed,
    Indexed.Graded.ask,Indexed.Rule.true_ex] at j
  obtain ⟨⟨g,l⟩,s,t,r⟩ := j
  rw [assertion,Form.true,Form.holds_ex]
  refine ⟨z,?_⟩
  change ((conditions Scales.basic).meet _).holds o (single z)
  rw [Form.holds,conditions_iff,compile_closed,Indexed.Rule.true_ex]
  refine ⟨⟨g,l⟩,s,t,r,d _ ((Indexed.Graded.test_iff _ _ false _ (Scales.base g l)).mp t) ?_⟩
  rw [Indexed.Rule.true_ex] at r
  obtain ⟨x,j⟩ := r
  rw [Indexed.Rule.ofFormula_iff,path_iff] at j
  exact ⟨x,j⟩

theorem introduce (p : Indexed.Rule 1)
    (d : ∀ {A : Type} {e : Rel A} {t : A → Rel A} (v : Fin 1 → A),
      Hierarchy.Scales e (Named t) (fun x => e x (v 0)) → p.trueAt e t v) :
    Proves bundle (truth (Key.term (assertion p))) :=
  introduceWithPath p fun v h _ => d v h

theorem substitution_replay : Proves bundle (truth (Key.term (assertion law))) :=
  introduce law law_of


/-! ## Coherence on represented values

A code assigns an element of a universe to each represented output.
Agreement on supplied inputs implies trace agreement when the inputs
cover the entire domain. This extra condition matters for dependent lookup.
-/

variable {α β : Type*} {d : Inputs α} {b : β → Completion} {f g : α → β}

def Covers (d : Inputs α) :=
  ∀ u v, (∀ x, d.supply x u = d.supply x v) → d.domain.agrees u v

theorem number_coverage : Covers numberInputs := by
  intro u v h
  apply (Domain.exact _ _ _).mp
  change app (value (numbers.comp (post numbers))) u =
    app (value (numbers.comp (post numbers))) v
  rw [DataTerms.value_comp,comp_apply,comp_apply,numbers_iff]
  intro m
  rw [post,DataTerms.value_app,ScottData.vb,ScottData.vb,numbers_iff]
  exact fun n => h (m,n)

theorem list_coverage : Covers (listInputs id) := by
  intro u v h
  apply (Domain.exact _ _ _).mp
  apply (lists_iff _ _).mpr
  intro xs
  simpa only [listInputs,listName,List.map_id] using h xs

/-- A related pair of representations identifies the same outputs. -/
def Related (b : β → Completion) (a : β → Part e U) :=
  ∀ x y, b x = b y ↔ a x = a y

theorem evaluate (s : Cover e ok V) (h : SelectionLaws e ok) (i : e U V)
    {a : β → Part e U} (r : Related b a) (p : Operation d b f) (q : Operation d b g)
    (x : α) :
    d.supply x (value p.term) = d.supply x (value q.term) ↔
      respects e U V (a (f x)).val (a (g x)).val := by
  rw [p.run,q.run,r,substitution s h i,leibniz_iff]

theorem coherent (s : Cover e ok V) (h : SelectionLaws e ok) (i : e U V)
    {a : β → Part e U} (r : Related b a) (p : Operation d b f) (q : Operation d b g)
    (k : Covers d) :
    Valid (value (p.compare q).project) ↔
      ∀ x, respects e U V (a (f x)).val (a (g x)).val := by
  rw [Query.meaning]
  exact ⟨fun j x => (evaluate s h i r p q x).mp (d.respect _ _ j x),
    fun j => k _ _ fun x => (evaluate s h i r p q x).mpr (j x)⟩

/-- Named predicates are observed by application to the membership table. -/
theorem callable {z : Completion} {U V : Data concrete z}
    (s : Cover (edge concrete z) (Named (table concrete z)) V)
    (h : SelectionLaws (edge concrete z) (Named (table concrete z)))
    (i : edge concrete z U V) {a : β → Part (edge concrete z) U} (r : Related b a)
    (p : Operation d b f) (q : Operation d b g) (k : Covers d) :
    Valid (value (p.compare q).project) ↔
      ∀ x, ∀ t : Subsets (edge concrete z) U V,
        app (app (head concrete z) t.val.val) (a (f x)).val.val = value .bottom →
        app (app (head concrete z) t.val.val) (a (g x)).val.val = value .bottom := by
  rw [coherent s h i r p q k]
  exact ⟨fun j x t => j x _ t.property.1 t.property.2,
    fun j x t ht u => j x ⟨t,ht,u⟩⟩

theorem reading (p : Form 0) : Valid (value (Key.term p)) ↔ p.true concrete := by
  rw [← Key.valid,Key.query,Work.proof_iff,validity]

theorem no_false : ¬ Proves bundle (truth Work.absurd) :=
  false_underivable certified


/-! ## A concrete instance on numbers

A shared inductive set supplies distinct names for every finite numeral.
The encoding is chosen once for both sides of every operation.
-/

theorem numeral_names (u : Cover e ok U) (h : SelectionLaws e ok) :
    ∃ a : ℕ → Part e U, Related Cut.numeral a ∧
      ∀ n z, e z (a (n+1)).val ↔ e z (a n).val ∨ z = (a n).val := by
  obtain ⟨w,j,⟨x,k,_⟩,step⟩ := u.infinite
  have next (y : Part e w) : ∃ t : Part e w, ∀ z, e z t.val ↔ e z y.val ∨ z = y.val := by
    obtain ⟨t,l,m⟩ := step y.val y.property
    exact ⟨⟨t,l⟩,m⟩
  choose succ spec using next
  let r (n : ℕ) : Part e w := Nat.rec ⟨x,k⟩ (fun _ y => succ y) n
  let a (n : ℕ) : Part e U := ⟨(r n).val,u.trans w j _ (r n).property⟩
  have inc (n z) : e z (a (n+1)).val ↔ e z (a n).val ∨ z = (a n).val := spec (r n) z
  have lt (m n : ℕ) (d : m < n) : e (a m).val (a n).val := by
    induction n with
    | zero => omega
    | succ n ih =>
      apply (inc n _).mpr
      rcases Nat.lt_succ_iff.mp d |>.eq_or_lt with rfl|l
      · exact Or.inr rfl
      exact Or.inl (ih l)
  have ne (m n : ℕ) (d : m < n) (i : a m = a n) : False := by
    have l := lt m n d
    rw [i] at l
    exact Hierarchy.asymm h.universeOf l l
  refine ⟨a,fun m n => ⟨fun v => congrArg a (Cut.num_inj v),fun v => ?_⟩,inc⟩
  rcases lt_trichotomy m n with t | rfl | t
  · exact (ne m n t v).elim
  · rfl
  exact (ne n m t v.symm).elim

/-- Extract two adjacent levels of a single witness from the closed assertion. -/
theorem nested :
    ∃ (z : Completion) (U V : Data concrete z),
      let e := edge concrete z
      let ok := Named (table concrete z)
      SelectionLaws e ok ∧ Cover e ok U ∧ Cover e ok V ∧ e U V := by
  have j := (Key.valid _).mp levels
  rw [premise,Scales.premise,Form.true,Form.holds_ex] at j
  obtain ⟨z,w⟩ := j
  have l : (Scales.acceptsAt 7).holds concrete (single z) := w.1
  rw [Scales.acceptsAt,Form.holds,conditions_iff,compile_closed,
    Indexed.Graded.ask,Indexed.Rule.true_ex] at l
  obtain ⟨⟨g,m⟩,s,t,r⟩ := l
  have k := (Indexed.Graded.test_iff _ _ false _ (Scales.base g m)).mp t
  rw [Indexed.Rule.true_ex] at r
  obtain ⟨V,r⟩ := r
  rw [Indexed.Rule.ofFormula_iff,path_iff] at r
  obtain ⟨hv,U,i,hu,_⟩ := r
  exact ⟨z,U,V,k.ambient,k.cover hu,k.cover hv,i⟩

/-- The very same model interprets every pair of binary numerical operations. -/
theorem numeric_model :
    ∃ (z : Completion) (U V : Data concrete z)
      (a : ℕ → Part (edge concrete z) U),
      let e := edge concrete z
      let ok := Named (table concrete z)
      SelectionLaws e ok ∧ Cover e ok U ∧ Cover e ok V ∧ e U V ∧
      Related Cut.numeral a ∧
      ∀ {f g : ℕ × ℕ → ℕ} (p : Operation numberInputs Cut.numeral f)
        (q : Operation numberInputs Cut.numeral g),
        Valid (value (p.compare q).project) ↔
          ∀ x, respects e U V (a (f x)).val (a (g x)).val := by
  obtain ⟨z,U,V,h,u,v,i⟩ := nested
  obtain ⟨a,r,_⟩ := numeral_names u h
  exact ⟨z,U,V,a,h,u,v,i,r,fun p q => coherent v h i r p q number_coverage⟩


/-! ## Using trace deductions under logical binders

A test applies an arbitrary program to an observed result and compares
the output with an arbitrary parameter. This includes the zero tests
used for membership in a callable set.
-/

def tests (q : Projection.Query) : Form 0 :=
  let test (t : Term) : Form 2 := .eq (.ap (.var 1) (.lit t)) (.var 0)
  .all (.all (.imp (test (q.inputs.close q.lhs)) (test (q.inputs.close q.rhs))))

theorem tests_iff (q : Projection.Query) :
    Valid (value (Key.term (tests q))) ↔ Valid (value q.project) := by
  rw [reading,Projection.Query.project,← validity,valid_atom]
  simp only [tests,Form.true,Form.holds,Form.holds_imp,Exp.run]
  change (∀ u w, app u (value (q.inputs.close q.lhs)) = w →
    app u (value (q.inputs.close q.rhs)) = w) ↔ _
  constructor
  · intro h
    have j := h (value .identity) _ rfl
    change app (value .identity) _ = app (value .identity) _ at j
    rw [ScottData.vi,ScottData.vi] at j
    exact j.symm
  intro h u w k
  rwa [← h]

theorem tests_replay (q : Projection.Query)
    (d : Eqn (q.inputs.close q.lhs) (q.inputs.close q.rhs)) :
    Proves bundle (truth (Key.term (tests q))) := by
  let eqn : Form 0 := .eq (.lit (q.inputs.close q.lhs)) (.lit (q.inputs.close q.rhs))
  have k : Proves bundle (claim eqn) :=
    (valid_iff _).mp (Signed.lift local_in (d.arg .k).valid.proves)
  apply (valid_iff _).mpr
  apply (Key.derive_iff core_in _).mpr
  apply FirstOrder.derive core_in k
  intro A _ o h
  simp only [eqn,tests,Form.true,Form.holds,Form.holds_imp,Exp.run] at h ⊢
  intro u w j
  rwa [← h]

theorem sum_tests : Proves bundle (truth (Key.term (tests sums))) :=
  tests_replay sums addComm

theorem sum_membership :
    ∃ (z : Completion) (U V : Data concrete z)
      (a : ℕ → Part (edge concrete z) U),
      let e := edge concrete z
      Related Cut.numeral a ∧ e U V ∧
      ∀ m n, respects e U V (a (m+n)).val (a (n+m)).val := by
  obtain ⟨z,U,V,a,_,_,_,i,r,j⟩ := numeric_model
  let p := binaryNat (· + ·) addition read_add
  have k := (tests_iff sums).mp ((validity _).mp (sum_tests.sound certified))
  exact ⟨z,U,V,a,r,i,fun m n => (j p p.flip).mp k (m,n)⟩

end Hstar.Observation.Completion.Projection.Unified
