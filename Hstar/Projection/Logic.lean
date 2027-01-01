module

public import Hstar.Projection.Induction
public import Hstar.Oracle.AppliedScales
import Hstar.Oracle.FixRespectFlatModel

/-! # A shared open presentation for traces and callable sets

The logical rules consume ordinary equations and feed equations back.
All substitutions in the open model range over the completion.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Projection.Unified
open Reflection Work Flat Schema
open Shallow.Basis (concrete)
open Seeded.Clauses (dot put sub)
open DataTerms (value)
local notation "E" => Expr ℕ
local notation "v" => Expr.var (α := ℕ)
local notation "c" => Expr.const (α := ℕ)
local infixl:70 " •ₐ " => app

def literal : Mixed.Pattern → Literal
  | .eq x y => .eq x y
  | .fact _ x => .proof x

def rule (r : Mixed.Rule) : Clause := ⟨r.inputs.map literal,literal r.output⟩

def logic := (Alias.list true).map rule

def basis := Schema.closed ++ [rule Exchange.reflect] ++ UnaryHorn.computation.map equation ++ logic

theorem exact_basis : basis.map Clause.family = core true := rfl

theorem top_iff (x : Completion) : Seq (value Spell.top) x ↔ Valid x :=
  ⟨fun i => ⟨i.2.1,fun e => i.apply (true_top.2 e)⟩,fun i =>
    ⟨true_top.1,i.1,fun e _ => i.2 e⟩⟩

theorem reflect_sound (σ : ℕ → Completion) : (rule Exchange.reflect).holds σ := by
  change Exchange.meaning (concrete.push (value Spell.top) (concrete.atom (σ 0) (σ 1))) → _
  rw [Exchange.push_iff,top_iff,equal_iff]
  exact id

theorem pull (x y : Completion) (h : Exchange.meaning x) :
    Exchange.meaning (comp x y) := by
  obtain ⟨p,q,rfl,k⟩ := h
  exact ⟨_,_,concrete.push_dot _ _ _,k.pull y⟩

theorem transport {p : Completion} (hp : Seq p p) (x y z : Completion) :
    Seq (concrete.push (concrete.atom x y)
      (Semantic.neg (Semantic.neg (comp p (concrete.push y z)))))
      (comp p (concrete.push x z)) := by
  have h := hp.1.pull (concrete.push y z)
  exact (Seq.pair (Seq.left (Seq.atom x y) h.neg.neg.refl)
    ((Seq.right (Seq.atom x y) h.neg.neg.refl).trans (Seq.dne h.refl))).trans
      (hp.leibniz x y z)

theorem collect {p : Completion} (h : Seq p p) :
    Seq (concrete.all (Annihilator.name p)) (concrete.atom (concrete.ap concrete.k concrete.bot) (concrete.ap concrete.k concrete.top)) := by
  have hf := LocalJoin.form_univ
    (Semantic.form_both Annihilator.row_form (Annihilator.tests_form h.1))
  refine ⟨hf.all,Form.atom _ _,fun e u => ?_⟩
  exact ((holds_all hf.all e).mp u (Polar.hull (fun x => Holds p (pair x e)))
    ((Annihilator.name_at h.1 _ e).mpr (Polar.zero _))).elim


theorem constant_read (σ : ℕ → Completion) (x : E) (h : Alias.width x = 0) :
    read σ x = value (x.eval (fun _ => .k)) := by
  induction x with
  | var => simp [Alias.width] at h
  | const => rfl
  | app x y a b =>
    rw [Alias.width] at h
    have h : Alias.width x = 0 ∧ Alias.width y = 0 := by omega
    rw [Schema.read,Expr.eval,DataTerms.value_app,a h.1,b h.2]

theorem closed_fact (σ : ℕ → Completion) (x : E) (h : Alias.width x = 0)
    (m : raw (Mixed.plain ⟨[], (), x⟩) ∈ core true) : Exchange.meaning (read σ x) := by
  rw [constant_read σ x h]
  exact core_certified true _ m (fun _ => .k) trivial

theorem logic_sound (σ : ℕ → Completion) : logic.Forall (Clause.holds σ) := by
  have dotAt (p q : E) : read σ (dot p q) = concrete.dot (read σ p) (read σ q) := rfl
  have pairAt (p q : E) : read σ (put p q) = concrete.push (read σ p) (read σ q) := rfl
  have atomAt (p q : E) : read σ (Raw.atom p q) = concrete.atom (read σ p) (read σ q) := rfl
  have negAt (p : E) : read σ (Raw.neg p) = Semantic.neg (read σ p) := by
    simp only [Raw.neg,Raw.deny,dot,Schema.read,unc,second_value]
    rfl
  have denyAt (p : E) : read σ (Raw.deny p) = concrete.all (read σ p) := by
    simp only [Raw.deny,dot,Schema.read,unc]
    rfl
  have hd : read σ (c Formal.first) = concrete.hd := first_value
  have tl : read σ (c Formal.second) = concrete.tl := second_value
  have fail : read σ Raw.failure = concrete.atom (concrete.ap concrete.k concrete.bot)
      (concrete.ap concrete.k concrete.top) := by
    simp only [Raw.failure,Raw.atom,put,Seeded.Clauses.bin,sub,dot,Seeded.Clauses.mark,
      Schema.read,DataTerms.value_bot,show value Term.top = embed (Top.top : Behavior) from congrArg embed Behavior.denote_top]
    rfl
  have call (x y : E) : read σ (sub x y) = concrete.sub (read σ x) (read σ y) := rfl
  have bot : read σ (.app (c .k) (c .bottom)) = app concrete.k concrete.bot := by
    simp only [Schema.read,DataTerms.value_bot]
    rfl
  simp only [logic,Alias.list,FoldPair.core,FoldPair.rules,FoldPair.shared,List.cons_append,
    List.nil_append,List.map_cons,List.map_nil,List.Forall]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [Clause.holds,rule,Mixed.plain,FoldPair.chain,FoldPair.both,
    FoldPair.first,ite_true,FoldPair.left,FoldPair.right,Leibniz.substitute,
    Single.pull,Rejection.rule,Rejection.counit,Pairs.rule,Uniform.rule,Raw.rule,Raw.counter,
    Pairs.fixed,Annihilator.collectRule,Annihilator.request,Raw.imp,Raw.ok,Raw.seq,Raw.conclude,
    List.map_cons,List.map_nil,List.Forall,literal,Literal.holds,pairAt,dotAt,atomAt,
    negAt,denyAt,hd,tl,fail,bot,call,Exchange.push_iff]
  · exact fun h => h.1.trans h.2
  · exact fun h => h.1.pair h.2
  · exact fun h => transport h _ _ _
  · intro _
    apply closed_fact σ Single.key (by decide)
    apply Work.inside (List.Subset.refl _)
    simp [FoldPair.zero,FoldPair.core,FoldPair.rules,FoldPair.shared,Single.start]
  · exact fun h => pull _ _ h.1
  · exact fun h => Seq.left h.1 h.2
  · exact fun h => Seq.right h.1 h.2
  · exact (Seq.fresh _ _).mpr
  · exact fun h => (Seq.fresh _ _).mp (Seq.reject h)
  · exact fun h => FixRespect.plain_valid (σ 0) (comp concrete.hd concrete.hd)
      (comp concrete.tl concrete.hd) (σ 1) h
  · exact fun h => collect (p := σ 0) h
  · intro _
    apply closed_fact σ Double.separation.output (by decide)
    exact Work.inside (List.Subset.refl _) (.head _)


open FirstOrder FirstOrder.Applying

def premise := Scales.premise 7

def assumeLevels : Clause := ⟨[],.proof (.const (Formal.push Spell.top (Key.term premise)))⟩

def exchange := equivalence (.proof (put (c Spell.top) (v 0))) (.valid (v 0))

def draft := basis ++ [assumeLevels] ++ (literals ++ traces) ++ exchange

def bundle := Key.compact true premise ++ (bridges ++ rows) ++ exchange.map Clause.family

theorem exact : draft.map Clause.family = bundle := by
  rw [draft,List.map_append,List.map_append,List.map_append,exact_basis]
  rfl

theorem allowed : draft.all Clause.allowed = true := by decide

theorem levels : (Key.query premise).True := by
  have m : assume (Key.query premise) ∈ Scales.theory true 7 :=
    List.mem_append_right _ (.head _)
  exact Scales.eight true _ m (fun _ => .k) trivial

theorem sound (σ : ℕ → Completion) : draft.Forall (Clause.holds σ) := by
  have k := Schema.sound σ
  rw [Schema.rules,List.forall_append,List.forall_append,List.forall_append] at k
  rw [draft,List.forall_append,List.forall_append,List.forall_append,basis,
    List.forall_append,List.forall_append,List.forall_append,List.forall_append]
  have h : Exchange.meaning (concrete.push (value Spell.top) (σ 0)) ↔ Valid (σ 0) :=
    (Exchange.push_iff ..).trans (top_iff _)
  exact ⟨⟨⟨⟨⟨⟨k.1.1.1,reflect_sound σ⟩,k.1.1.2⟩,logic_sound σ⟩,fun _ => levels⟩,
    k.1.2,k.2⟩,h.mp,h.mpr⟩

theorem literal_at (σ : ℕ → Term) (p : Literal) :
    (p.ground σ).True ↔ p.holds (value ∘ σ) := by
  have k (x : E) : value (x.eval σ) = read (value ∘ σ) x := by
    induction x with
    | var | const => rfl
    | app x y i j => rw [Expr.eval,DataTerms.value_app,Schema.read,i,j]
  cases p <;> simp only [Literal.ground,Literal.holds,Claim.True,Work.truth,Tag.read,k,Valid]

theorem certified : Certified bundle := by
  rw [← exact]
  intro f m σ h
  obtain ⟨r,i,rfl⟩ := List.mem_map.mp m
  apply (literal_at σ r.conclusion).mpr
  apply List.forall_iff_forall_mem.mp (sound (value ∘ σ)) r i
  exact List.forall_iff_forall_mem.mpr fun p j => (literal_at σ p).mp
    (List.forall_iff_forall_mem.mp h _ (List.mem_map_of_mem j))

theorem core_in : core true ⊆ bundle :=
  fun _ k => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ k))

theorem local_in : Projection.theory ⊆ bundle := by
  intro f i
  rcases List.mem_append.mp i with j | j
  · rcases List.mem_append.mp j with h | h
    · apply core_in
      obtain ⟨r,m,rfl⟩ := List.mem_map.mp h
      apply List.mem_map_of_mem
      exact (List.mem_append.mp m).elim (List.mem_append_left _)
        (fun u => List.mem_append_right _ (.tail _ (List.mem_append_left _ u)))
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ h))
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ j))

theorem valid_iff (p : Term) :
    Proves bundle (truth p) ↔ Proves bundle (seq Spell.top p) := by
  have k : exchange.map Clause.family ⊆ bundle := fun _ m => List.mem_append_right _ m
  constructor
  · intro h
    apply Proves.fire (k (.tail _ (.head _))) (fun _ => p)
    exact fun _ i => (List.mem_singleton.mp i).symm ▸ h
  intro h
  apply Proves.fire (k (.head _)) (fun _ => p)
  exact fun _ i => (List.mem_singleton.mp i).symm ▸ h

theorem transfer {p : FirstOrder.Form 0}
    (h : ∀ {A : Type} [Nonempty A] (o : FirstOrder.Ops A), premise.true o → p.true o) :
    Proves bundle (truth (Key.term p)) := by
  have m : assume (Key.query premise) ∈ bundle :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (.head _)))
  apply (valid_iff _).mpr
  apply (Key.derive_iff core_in p).mpr
  exact FirstOrder.derive core_in ((Key.derive_iff core_in premise).mp
    (.fire m (fun _ => .k) (fun _ i => nomatch i))) h

end Hstar.Observation.Completion.Projection.Unified
