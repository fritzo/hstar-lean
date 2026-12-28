module

public import Hstar.Oracle.HornDischarge
import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedClosure

/-! # Families of Horn clauses indexed by completed values -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Horn

local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)
local notation "B" => embed (Algebra.denote Term.b)
local notation "C" => embed (Algebra.denote Term.c)
local notation "PAIR" => embed (Algebra.denote Term.pair)

/-- The index can carry evidence. Only its representation is used at runtime. -/
structure Family (ι : Type) where
  key : ι → Completion
  enum : Completion
  spec : ∀ f z, app enum f ≤ z ↔ ∀ i, app f (key i) ≤ z

variable {ι α β : Type}

theorem Family.apply_eq (e : Family ι) (f : Completion) :
    app e.enum f = ⨆ i, app f (e.key i) :=
  le_antisymm ((e.spec _ _).mpr fun i => le_iSup (fun i => app f (e.key i)) i)
    (iSup_le ((e.spec _ _).mp le_rfl))

theorem Family.member (e : Family ι) (f : Completion) (i : ι) :
    app f (e.key i) ≤ app e.enum f :=
  (e.spec _ _).mp le_rfl i

def codeFamily (s : HuffmanCode.CodeShape) : Family (HuffmanCode.CodeTerm s) where
  key t := embed t.code
  enum := embed (HuffmanCode.enumCode s)
  spec f z := by
    constructor
    · intro h t
      rw [app_left]
      exact iSup_le fun b => (HuffmanCode.enum_le s b.val z).mp
        ((embed_app_le le_rfl b.property).trans h) t
    intro h
    rw [app_right]
    exact iSup_le fun b => (HuffmanCode.enum_le s b.val z).mpr fun t =>
      (embed_app_le b.property le_rfl).trans (h t)

theorem pair_at (r s f : Completion) : app (pair r s) f = app (app f r) s := by
  unfold pair
  approximate_completion
  exact Algebra.pair_apply _ _ _

theorem admissible_iff (f z : Completion) :
    app A f ≤ z ↔ ∀ r s, comp r s ≤ I → app (app f r) s ≤ z := by
  rw [A_eq_sSup_completedPairs, sSup_eq_iSup]
  simp only [iSup_app_left, iSup_le_iff]
  constructor
  · intro h r s hrs
    rw [← pair_at]
    exact h _ ⟨r,s,hrs,rfl⟩
  rintro h _ ⟨r,s,hrs,rfl⟩
  rw [pair_at]
  exact h _ _ hrs

theorem pair_le_iff (r s : Completion) : pair r s ≤ A ↔ comp r s ≤ I := by
  constructor
  · intro h
    have hh := app_mono h (le_refl B)
    rw [pair_at] at hh
    exact hh.trans ((admissible_iff _ _).mpr fun _ _ h => h)
  intro h
  rw [A_eq_sSup_completedPairs]
  exact le_sSup ⟨r,s,h,rfl⟩

/-- Curry the consumer of a Church pair before passing it to a binary binder. -/
def curryConsumer := app (app C (comp B B)) PAIR

theorem curry_at (f r s : Completion) :
    app (app (app curryConsumer f) r) s = app f (pair r s) := by
  rw [curryConsumer, tran_apply, comp_apply]
  change app (app (comp (app B f) PAIR) r) s = _
  rw [comp_apply]
  exact comp_apply _ _ _

def pairFamily : Family {p : Completion × Completion // comp p.1 p.2 ≤ I} where
  key p := pair p.val.1 p.val.2
  enum := comp A curryConsumer
  spec f z := by
    rw [comp_apply, admissible_iff]
    simp only [curry_at]
    exact ⟨fun h p => h _ _ p.property, fun h r s hrs => h ⟨(r,s),hrs⟩⟩

/-- Pointwise formation of a gate under a shared parameter. -/
def whenAt (x f : Completion) := app (app S (comp S (comp (app C I) x))) f

theorem whenAt_apply (x f i : Completion) :
    app (whenAt x f) i = gate (app x i) (app f i) := by
  rw [whenAt, subs_apply, comp_apply, comp_apply, gate]

def emit (d z : Completion) := comp K (comp d z)

def clauses (e : Family ι) (d x y z : Completion) :=
  app e.enum (whenAt x (whenAt y (emit d z)))

theorem clauses_le (e : Family ι) (d x y z u : Completion) :
    clauses e d x y z ≤ u ↔ ∀ i, gate (app x (e.key i))
      (gate (app y (e.key i)) (app K (app d (app z (e.key i))))) ≤ u := by
  simp only [clauses, e.spec, whenAt_apply, emit, comp_apply]

/-- Source facts and rules may have different sets of parameters. -/
structure Program (α β : Type) where
  facts : Family α
  ruleset : Family β
  test : Completion
  name : Completion
  delta : Completion
  left : Completion
  right : Completion
  out : Completion

namespace Program
variable (p : Program α β)

def seed := app p.facts.enum (app (app S p.test) (comp p.delta p.name))
def gen := clauses p.ruleset p.delta p.left p.right p.out
def D := theory p.gen p.seed
def T := app p.D BOT

def source (i : α) := app p.delta (app p.name (p.facts.key i))
def result (j : β) := app p.delta (app p.out (p.ruleset.key j))
def lhs (j : β) := app p.left (p.ruleset.key j)
def rhs (j : β) := app p.right (p.ruleset.key j)
def flag (i : α) := app p.test (p.facts.key i)

theorem seed_le (t : Completion) :
    p.seed ≤ t ↔ ∀ i, app (p.flag i) (p.source i) ≤ t := by
  simp only [seed, p.facts.spec, subs_apply, comp_apply, flag, source]

theorem gen_le (t : Completion) :
    app p.gen t ≤ t ↔ ∀ j, app (app t (p.lhs j)) (app (app t (p.rhs j))
      (p.result j)) ≤ t := by
  unfold gen clauses
  rw [p.ruleset.apply_eq, iSup_app_left, iSup_le_iff]
  simp only [whenAt_apply, gate_apply, emit, comp_apply, k_apply, lhs, rhs, result]

inductive Proof : Completion → Type where
  | fact (i : α) {x : Completion} : I ≤ p.flag i → I ≤ app (p.source i) x → Proof x
  | fire (j : β) {x : Completion} :
      Proof (p.lhs j) → Proof (p.rhs j) → I ≤ app (p.result j) x → Proof x

theorem fact_le (i : α) (hi : I ≤ p.flag i) : app K (p.source i) ≤ p.D := by
  apply (seeded_iff _ _ _).mpr
  intro t hb _
  rw [k_apply]
  exact (identity_apply _).ge.trans ((app_mono hi le_rfl).trans ((p.seed_le _).mp hb i))

theorem rule_le (j : β) :
    gate (p.lhs j) (gate (p.rhs j) (app K (p.result j))) ≤ p.D := by
  have h : p.gen ≤ p.D := (seeded_iff _ _ _).mpr fun _ _ ht => ht
  exact (clauses_le _ _ _ _ _ _).mp h j

theorem Proof.sound {p : Program α β} {x : Completion} (d : p.Proof x) :
    I ≤ app p.T x := by
  induction d with
  | fact i hi hx => exact hx.trans (app_mono ((const_le_iff _ _).mp (p.fact_le i hi)) le_rfl)
  | fire j _ _ hx hl hr =>
    have hh : app K (p.result j) ≤ p.D := discharge hr (discharge hl (p.rule_le j))
    exact hx.trans (app_mono ((const_le_iff _ _).mp hh) le_rfl)

def sharp (a : Completion) := a = BOT ∨ a = I

/-- Only probes used by clauses and the query need to separate misses from hits. -/
def SharpAt (x : Completion) :=
  (∀ i, sharp (app (p.source i) x)) ∧ (∀ j, sharp (app (p.result j) x))

/-- A row enters the bound only after a finite derivation of its premises. -/
def bound :=
  (⨆ i : {i // I ≤ p.flag i}, p.source i.val) ⊔
  (⨆ j : {j // Nonempty (p.Proof (p.lhs j)) ∧ Nonempty (p.Proof (p.rhs j))},
    p.result j.val)

theorem bound_read (x : Completion) (hs : p.SharpAt x) :
    app p.bound x = BOT ∨ (app p.bound x = I ∧ Nonempty (p.Proof x)) := by
  have upper : app p.bound x ≤ I := by
    rw [bound, sup_app, iSup_app_left, iSup_app_left]
    have le {a : Completion} (h : sharp a) : a ≤ I :=
      h.elim (fun he => he.le.trans (embed_bot_le _)) Eq.le
    exact sup_le (iSup_le fun i => le (hs.1 i.val)) (iSup_le fun j => le (hs.2 j.val))
  by_cases h : I ≤ app p.bound x ∧ Nonempty (p.Proof x)
  · exact .inr ⟨le_antisymm upper h.1, h.2⟩
  left
  refine le_antisymm ?_ (embed_bot_le _)
  rw [bound, sup_app, iSup_app_left, iSup_app_left]
  refine sup_le (iSup_le fun i => ?_) (iSup_le fun j => ?_)
  · rcases hs.1 i.val with he | he
    · exact he.le
    exact False.elim (h ⟨he.ge.trans (app_mono
      (le_sup_of_le_left (le_iSup_of_le i le_rfl)) le_rfl), ⟨.fact i.val i.property he.ge⟩⟩)
  · rcases hs.2 j.val with he | he
    · exact he.le
    exact False.elim (h ⟨he.ge.trans (app_mono (le_sup_of_le_right (le_iSup_of_le j le_rfl))
      le_rfl), ⟨.fire j.val j.property.1.some j.property.2.some he.ge⟩⟩)

structure Sharp : Prop where
  flag : ∀ i, sharp (p.flag i)
  left : ∀ j, p.SharpAt (p.lhs j)
  right : ∀ j, p.SharpAt (p.rhs j)

theorem exact_table (hs : p.Sharp) : p.T = p.bound := by
  apply le_antisymm
  · rw [T, D, theory_bot]
    apply closure_le
    · apply (p.seed_le _).mpr
      intro i
      rcases hs.flag i with h | h
      · rw [h, bot_apply]
        exact embed_bot_le _
      rw [h, identity_apply]
      exact le_sup_of_le_left (le_iSup_of_le ⟨i,h.ge⟩ le_rfl)
    apply (p.gen_le _).mpr
    intro j
    rcases p.bound_read _ (hs.left j) with hl | ⟨hl,dl⟩
    · rw [hl, bot_apply]
      exact embed_bot_le _
    rw [hl, identity_apply]
    rcases p.bound_read _ (hs.right j) with hr | ⟨hr,dr⟩
    · rw [hr, bot_apply]
      exact embed_bot_le _
    rw [hr, identity_apply]
    exact le_sup_of_le_right (le_iSup_of_le ⟨j,dl,dr⟩ le_rfl)
  refine sup_le (iSup_le fun i => (const_le_iff _ _).mp (p.fact_le i.val i.property))
    (iSup_le fun j => (const_le_iff _ _).mp ?_)
  exact discharge j.property.2.some.sound (discharge j.property.1.some.sound (p.rule_le j.val))

theorem exact_hit (hs : p.Sharp) (x : Completion) (hx : p.SharpAt x) :
    I ≤ app p.T x ↔ Nonempty (p.Proof x) := by
  refine ⟨fun h => ?_, fun ⟨d⟩ => d.sound⟩
  rw [p.exact_table hs] at h
  rcases p.bound_read x hx with he | ⟨_,d⟩
  · rw [he, embed_le_iff] at h
    exact False.elim (Plotkin.idB_ne_bot (le_bot_iff.mp h))
  exact d

end Program
end Hstar.Observation.Completion.Horn
