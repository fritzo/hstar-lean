module

public import Hstar.KernelRun.Reflection
public import Hstar.KernelQuote.TreeGuard

/-! # Four laws for equality and application of represented source terms

The parameter is a finite classifier for the source relation. Tree
membership is an equation. All other premises are positive observations
of convergence. The background theory needs only the nine head rules.
-/

@[expose] public section
namespace Hstar.KernelRun.Native.Quotient

open KernelQuote Action
open Observation (Behavior Completion)
open Observation.Completion (app embed app_embed embedding)
open Observation.Completion.Reflection.Work hiding embed
open Observation.Completion.DataTerms (value value_app)
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ◇ " => app
local infixl:70 " ▹ " => Term.app
local infixl:70 " ⋆ " => Expr.app
local notation "Q" => Term.quoteTree
local notation "X" => Expr.var (0 : Nat)
local notation "Y" => Expr.var (1 : Nat)

def tree (t : Open) : Atom :=
  .eq (.const TreeGuard.collect ⋆ t) (.const .continuation ⋆ t)

def node (x y : Open) : Open := .const .quotedNode ⋆ x ⋆ y

def image (p : Term) (t : Open) : Open := .const (Action.pack p) ⋆ (.const p ⋆ t)

def hit (p : Term) (x y : Open) : Atom :=
  .nle (.const matcher ⋆ y ⋆ (.const p ⋆ x)) (.const .bottom)

def leaf : Law := ⟨[],tree (.const .k)⟩
def join : Law := ⟨[tree X,tree Y],tree (node X Y)⟩
def identify (p : Term) : Law :=
  ⟨[tree X,tree Y,hit p X Y],.eq (image p X) (image p Y)⟩
def apply (p : Term) : Law :=
  ⟨[tree X,tree Y,hit p X X,hit p Y Y,hit p (node X Y) (node X Y)],
    .eq (image p X ⋆ image p Y) (image p (node X Y))⟩

def laws (p : Term) := head ++ [leaf,join,identify p,apply p]

/-! ## Soundness, including arbitrary substitutions -/

variable {R : QuotedTree → QuotedTree → Prop} {p : Term}

def Tree (x : Completion) := value TreeGuard.collect ◇ x = value .continuation ◇ x

def Hit (p : Term) (x y : Completion) :=
  ¬ value matcher ◇ y ◇ (value p ◇ x) ≤ value .bottom

def Image (p : Term) (x : Completion) := value (Action.pack p) ◇ (value p ◇ x)

open ExprQuotient (denote)

theorem hit_iff (h : Classifies R p) (x y : QuotedTree) :
    Hit p (denote x) (denote y) ↔ R x y := by
  change ¬ embed (val matcher) ◇ embed (Behavior.quoteTree y) ◇
    (embed (val p) ◇ embed (Behavior.quoteTree x)) ≤ value .bottom ↔ _
  rw [app_embed,app_embed,app_embed,Action.match_at]
  exact (Head.nonzero (ExprQuotient.matchTerm y ▹ (p ▹ Q x))).trans
    (read_row _ _ _ (h x))

theorem image_at (p : Term) (x : QuotedTree) :
    Image p (denote x) = value (Action.code p x) := by
  rw [Action.code,value_app,value_app]
  rfl

theorem node_at (x y : QuotedTree) :
    value .quotedNode ◇ denote x ◇ denote y = denote (.node x y) := by
  change value .quotedNode ◇ value (Q x) ◇ value (Q y) = value (Q (.node x y))
  rw [← value_app,← value_app]
  rfl

theorem join_sound {x y : Completion} (a : Tree x) (b : Tree y) :
    Tree (value .quotedNode ◇ x ◇ y) := by
  obtain ⟨u,rfl⟩ := (TreeGuard.exact _).mp a
  obtain ⟨v,rfl⟩ := (TreeGuard.exact _).mp b
  rw [node_at]
  exact TreeGuard.tree _

theorem identify_sound (h : Classifies R p) (e : Congruence R)
    {x y : Completion} (a : Tree x) (b : Tree y) (c : Hit p x y) :
    Image p x = Image p y := by
  obtain ⟨u,rfl⟩ := (TreeGuard.exact _).mp a
  obtain ⟨v,rfl⟩ := (TreeGuard.exact _).mp b
  rw [image_at,image_at]
  have k := (hit_iff h u v).mp c
  exact congrArg embed ((h.equal e (e.trans k (e.symm k))).mpr k)

theorem apply_sound (h : Classifies R p) (e : Congruence R)
    {x y : Completion} (a : Tree x) (b : Tree y) (c : Hit p x x) (d : Hit p y y)
    (k : Hit p (value .quotedNode ◇ x ◇ y) (value .quotedNode ◇ x ◇ y)) :
    Image p x ◇ Image p y = Image p (value .quotedNode ◇ x ◇ y) := by
  obtain ⟨u,rfl⟩ := (TreeGuard.exact _).mp a
  obtain ⟨v,rfl⟩ := (TreeGuard.exact _).mp b
  rw [node_at] at k ⊢
  rw [image_at,image_at,image_at,← value_app]
  rw [value,app_value,value]
  exact congrArg embed (h.apply e ((hit_iff h _ _).mp c) ((hit_iff h _ _).mp d)
    ((hit_iff h _ _).mp k))

theorem certified (h : Classifies R p) (e : Congruence R) : Certified (base (laws p)) := by
  rw [laws,base,List.map_append]
  apply Head.certified.append
  intro c m σ r
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl <;>
    simp only [leaf,join,identify,apply,Law.family,tree,node,hit,image,List.map_cons,List.map_nil,
      List.forall_cons,Atom.eval,Expr.eval,Claim.True,value_app] at r ⊢
  · exact TreeGuard.tree .leaf
  · exact join_sound r.1 r.2.1
  · exact identify_sound h e r.1 r.2.1 r.2.2.1
  exact apply_sound h e r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1


/-! ## Derivability in every sound extension -/

def guard (x : Term) := Claim.eq (TreeGuard.collect ▹ x) (Term.continuation ▹ x)
def observes (p x y : Term) := Claim.nle (matcher ▹ y ▹ (p ▹ x)) .bottom

theorem contains (p : Term) : Head.rules ⊆ base (laws p) := by
  rw [laws,base,List.map_append]
  exact fun _ m => List.mem_append_left _ m

variable {s : Bundle} (i : base (laws p) ⊆ s) (j : Certified s)
include i

theorem trees (x : QuotedTree) : Proves s (guard (Q x)) := by
  induction x with
  | leaf =>
    have m : leaf.family ∈ s := i (List.mem_map_of_mem (List.mem_append_right _ (.head _)))
    exact .fire m (fun _ => .k) (fun _ h => nomatch h)
  | node x y a b =>
    have m : join.family ∈ s :=
      i (List.mem_map_of_mem (List.mem_append_right _ (.tail _ (.head _))))
    apply Proves.fire m (Spine.args (Q x) (Q y) .k)
    intro r n
    change r ∈ [guard (Q x),guard (Q y)] at n
    rcases List.mem_cons.mp n with rfl|n
    · exact a
    cases List.mem_singleton.mp n
    exact b

include j

theorem observe (h : Classifies R p) {x y : QuotedTree} :
    Proves s (observes p (Q x) (Q y)) ↔ R x y := by
  rw [← hit_iff h]
  unfold observes
  rw [Head.exact (fun _ m => i (contains p m)) j,← Head.nonzero,Claim.True,value_app,value_app,value_app]
  rfl

theorem identify_derived (h : Classifies R p) {x y : QuotedTree} (a : R x y) :
    Proves s (.eq (Action.code p x) (Action.code p y)) := by
  have m : (identify p).family ∈ s :=
    i (List.mem_map_of_mem (List.mem_append_right _ (.tail _ (.tail _ (.head _)))))
  apply Proves.fire m (Spine.args (Q x) (Q y) .k)
  intro r n
  change r ∈ [guard (Q x),guard (Q y),observes p (Q x) (Q y)] at n
  simp only [List.mem_cons,List.not_mem_nil,or_false] at n
  rcases n with rfl|rfl|rfl
  · exact trees i _
  · exact trees i _
  exact (observe i j h).mpr a

theorem app_derived (h : Classifies R p) {f x : QuotedTree} (a : R f f) (b : R x x)
    (c : R (.node f x) (.node f x)) :
    Proves s (.eq (Action.code p f ▹ Action.code p x) (Action.code p (.node f x))) := by
  have m : (apply p).family ∈ s :=
    i (List.mem_map_of_mem (List.mem_append_right _ (.tail _ (.tail _ (.tail _ (.head _))))))
  apply Proves.fire m (Spine.args (Q f) (Q x) .k)
  intro r n
  change r ∈ [guard (Q f),guard (Q x),observes p (Q f) (Q f),observes p (Q x) (Q x),
    observes p (Q (.node f x)) (Q (.node f x))] at n
  simp only [List.mem_cons,List.not_mem_nil,or_false] at n
  rcases n with rfl|rfl|rfl|rfl|rfl
  · exact trees i _
  · exact trees i _
  · exact (observe i j h).mpr a
  · exact (observe i j h).mpr b
  exact (observe i j h).mpr c

theorem proved (h : Classifies R p) (e : Congruence R) {x y : QuotedTree} (a : R x x) :
    Proves s (.eq (Action.code p x) (Action.code p y)) ↔ R x y := by
  refine ⟨fun d => (h.equal e a).mp ?_,identify_derived i j h⟩
  exact embedding.injective (d.sound j)

end Hstar.KernelRun.Native.Quotient
