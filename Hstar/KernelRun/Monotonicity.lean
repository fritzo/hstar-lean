module

public import Hstar.KernelRun.Reflection
import Hstar.Oracle.WorkRealize
import Hstar.Oracle.CompletedLimits

/-! # When can a signed monotonicity rule be eliminated?

Three elementary order rules suffice for simultaneous monotonicity in
every finite application context. The nine computation rules alone
do not suffice even for one application.
-/

@[expose] public section
namespace Hstar.KernelRun.Native

open Observation.Completion.Reflection.Work Signed KernelQuote
local infixl:70 " ▹ " => Term.app

namespace Argument

/-- Three familiar order rules supplement left monotonicity in the nine rules. -/
def reflexive : Law := ⟨[],.le (.var 0) (.var 0)⟩
def chain : Law := ⟨[.le (.var 0) (.var 1),.le (.var 1) (.var 2)],.le (.var 0) (.var 2)⟩
def right : Law := ⟨[.le (.var 0) (.var 1)],
  .le (.app (.var 2) (.var 0)) (.app (.var 2) (.var 1))⟩

def ordered := head ++ [reflexive,chain,right]

theorem certified : Certified (base ordered) := by
  rw [ordered,base,List.map_append]
  apply Head.certified.append
  intro c m σ h
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at m
  have k := List.forall_iff_forall_mem.mp h
  rcases m with rfl|rfl|rfl
  · exact le_refl (Observation.Completion.DataTerms.value (σ 0))
  · exact le_trans (k _ (.head _)) (k _ (.tail _ (.head _)))
  simp only [Law.family,right,Atom.eval,Expr.eval,Claim.True,Observation.Completion.DataTerms.value_app]
  exact Observation.Completion.app_mono le_rfl (k _ (.head _))

def lowerSlot {n : Nat} (i : Fin n) := 2 * i.val
def upperSlot {n : Nat} (i : Fin n) := 2 * i.val + 1

/-- Give each input two slots, for its lower and upper value. -/
def simultaneous {n : Nat} (e : Expr (Fin n)) : Law :=
  ⟨(List.finRange n).map fun i => .le (.var (lowerSlot i)) (.var (upperSlot i)),
    .le (e.rename lowerSlot) (e.rename upperSlot)⟩

private theorem ren {α β : Type} (e : Expr α) (f : α → β) (σ : β → Term) :
    (e.rename f).eval σ = e.eval (σ ∘ f) := by
  induction e with
  | var | const => rfl
  | app a b i j => rw [Expr.rename,Expr.eval,i,j]; rfl

variable {s : Bundle} (h : base ordered ⊆ s)
include h

private theorem basic : Spine.rules ⊆ s :=
  Head.basic (fun _ i => h (List.mem_append_left _ i : _ ∈ base head ++ _))

private theorem up {x y : Term} (a : Proves s (.le x y)) (f : Term) :
    Proves s (.le (f ▹ x) (f ▹ y)) := by
  have m : right.family ∈ s := by apply h; simp [base,ordered]
  exact .fire m (Spine.args x y f) fun _ i => by cases i with
    | head => exact a
    | tail _ j => cases j

private theorem down {x y f : Term} (a : Proves s (.nle (f ▹ x) (f ▹ y))) :
    Proves s (.nle x y) := by
  have m : right.family ∈ s := by apply h; simp [base,ordered]
  refine .contra m (Spine.args x y f) .le .le (.head _) a ?_
  intro p i ne
  exact (ne (List.mem_singleton.mp i)).elim

private theorem through {x y z : Term} (a : Proves s (.le x y)) (b : Proves s (.le y z)) :
    Proves s (.le x z) := by
  have m : chain.family ∈ s := by apply h; simp [base,ordered]
  refine .fire m (Spine.args x y z) ?_
  intro p i
  change p ∈ [Claim.le x y,.le y z] at i
  simp only [List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl|rfl
  · exact a
  exact b

private theorem back {x y z : Term} (a : Proves s (.nle x z)) (b : Proves s (.le y z)) :
    Proves s (.nle x y) := by
  have m : chain.family ∈ s := by apply h; simp [base,ordered]
  refine .contra m (Spine.args x y z) .le .le (.head _) a ?_
  intro p i ne
  change p ∈ [Claim.le x y,.le y z] at i
  cases List.mem_singleton.mp ((List.mem_cons.mp i).resolve_left ne)
  exact b

private theorem point {α : Type} (e : Expr α) (a b : α → Term)
    (k : ∀ i, Proves s (.le (a i) (b i))) : Proves s (.le (e.eval a) (e.eval b)) := by
  induction e with
  | var i => exact k i
  | const t =>
    have m : reflexive.family ∈ s := by apply h; simp [base,ordered]
    exact .fire m (fun _ => t) (fun _ i => nomatch i)
  | app f x i j =>
    apply through h _ (up h j (f.eval b))
    refine .fire (basic h (by simp [Spine.rules] : Spine.mono ∈ _))
      (Spine.args (f.eval a) (f.eval b) (x.eval a)) ?_
    intro p u
    cases List.mem_singleton.mp u
    exact i

/-- Abstract all positions of the discharged comparison together. In a
reverse direction they may be distinct parameters with identical values. -/
private theorem reverse {α : Type} (e : Expr α) (a b : α → Term) (x y : Term)
    (k : ∀ i, Claim.le (a i) (b i) ≠ .le x y → Proves s (.le (a i) (b i)))
    (d : Proves s (.nle (e.eval a) (e.eval b))) : Proves s (.nle x y) := by
  let pick := fun i => if Claim.le (a i) (b i) = .le x y then none else some i
  let body := e.rename pick
  let u := fun t => Expr.extend a t ∘ pick
  have first : u x = a := by
    funext i
    simp only [u,Function.comp_apply,pick]
    split
    next p => exact (Claim.le.inj p).1.symm
    rfl
  have rest : ∀ i, Proves s (.le (u y i) (b i)) := by
    intro i
    simp only [u,Function.comp_apply,pick]
    split
    next p =>
      change Proves s (.le y (b i))
      rw [← (Claim.le.inj p).2]
      have m : reflexive.family ∈ s := by apply h; simp [base,ordered]
      exact .fire m (fun _ => b i) (fun _ j => nomatch j)
    next p => exact k i p
  have eq (z) : Proves s (.eq (body.abstract.eval a ▹ z) (e.eval (u z))) := by
    have j := Spine.reduce (basic h) (Expr.abstract_apply body a z)
    rw [show body = e.rename pick from rfl,ren] at j
    exact j
  have a' := eq x
  rw [first] at a'
  exact down h (.nle (back h d (point h e _ _ rest)) (.symm a') (.symm (eq y)))

omit h in
/-- Adding any application context's monotonicity rule, including every
contrapositive, preserves all signed deductions over the enriched basis. -/
theorem conservative {n : Nat} (e : Expr (Fin n)) :
    Conservative (base ordered) [(simultaneous e).family] := by
  apply iff_local.mpr
  intro c m σ xs p d
  cases List.mem_singleton.mp m
  let a := σ ∘ lowerSlot (n := n)
  let b := σ ∘ upperSlot (n := n)
  have mem (i : Fin n) : Claim.le (a i) (b i) ∈ ((simultaneous e).family σ).inputs := by
    simp only [simultaneous,Law.family,List.map_map,List.mem_map]
    exact ⟨i,List.mem_finRange i,rfl⟩
  have out : ((simultaneous e).family σ).output = Claim.le (e.eval a) (e.eval b) := by
    simp only [Law.family,simultaneous,Atom.eval,ren,a,b]
  cases d with
  | forward =>
    rw [out]
    exact point (fun _ j => List.mem_append_left _ j) e a b (fun i => given _ (mem i))
  | @reverse p q u hp hu r =>
    obtain ⟨z,j,rfl⟩ := List.mem_map.mp r
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp j
    rw [out] at hu
    cases hu
    cases hp
    refine reverse (fun _ j => List.mem_append_left _ j) e a b (a i) (b i) ?_
      (given _ (.head _))
    intro k ne
    exact given _ (.tail _ (List.mem_filter.mpr ⟨mem k,bne_iff_ne.mpr ne⟩))

end Argument

/-! ## A true Lean law that the nine rules alone cannot supply -/

namespace Argument
open Observation Realize Algebra
local notation "TOP" => (_root_.Top.top : Behavior)
local notation "BOT" => (⊥ : Behavior)

/-- A model of the nine rules only. Collapse every join to TOP. -/
local instance collapsed : CombinatoryAlgebra Behavior :=
  { (inferInstance : CombinatoryAlgebra Behavior) with j := TOP }

private def flat : Reading Behavior := ⟨fun _ _ => False,fun x y => x = y ∨ y = TOP⟩

private theorem top : (denote .top : Behavior) = TOP := by
  change denote .fixedPoint ⬝ (TOP) = TOP
  exact (fixedPoint_apply TOP).trans (Behavior.top_apply _)

private theorem bot : (denote .bottom : Behavior) = BOT := Behavior.denote_bottom

private theorem model : Model flat Head.rules := by
  intro c m σ h
  simp only [Head.rules,Head.extra,Spine.rules,List.mem_append,List.mem_cons,List.not_mem_nil,
    or_false] at m
  rcases m with (rfl|rfl|rfl|rfl) | (rfl|rfl|rfl|rfl|rfl)
  · exact s_apply _ _ _
  · exact k_apply _ _
  · have i : (denote (σ 0) : Behavior) = denote (σ 1) ∨ (denote (σ 1) : Behavior) = TOP :=
      List.forall_iff_forall_mem.mp h _ (.head _)
    rcases i with i|i
    · exact Or.inl (congrArg (fun f => f ⬝ denote (σ 2)) i)
    · exact Or.inr ((congrArg (fun f => f ⬝ denote (σ 2)) i).trans (Behavior.top_apply _))
  · change ¬ ((denote .top : Behavior) = denote .bottom ∨ (denote .bottom : Behavior) = TOP)
    rw [top,bot]
    exact fun i => Behavior.bot_ne_top (i.elim Eq.symm id)
  · exact (congrArg (fun f => f ⬝ denote (σ 0)) top).trans ((Behavior.top_apply _).trans top.symm)
  · exact (congrArg (fun f => f ⬝ denote (σ 0)) bot).trans ((Behavior.bot_apply _).trans bot.symm)
  · exact Or.inr ((congrArg (fun f => f ⬝ denote (σ 1)) (Behavior.top_apply (denote (σ 0)))).trans
      (Behavior.top_apply _))
  · exact Or.inr ((congrArg (fun f => f ⬝ denote (σ 1)) (Behavior.top_apply (denote (σ 0)))).trans
      (Behavior.top_apply _))
  · have i : (denote (σ 0) : Behavior) = denote (σ 1) ∨ (denote (σ 1) : Behavior) = TOP :=
      List.forall_iff_forall_mem.mp h _ (.head _)
    have j : ¬ ((denote (σ 0) : Behavior) = denote .bottom ∨ (denote .bottom : Behavior) = TOP) :=
      List.forall_iff_forall_mem.mp h _ (.tail _ (.head _))
    intro k
    rcases k with k|k
    · exact i.elim (fun e => j (.inl (e.trans k))) (fun e => j (.inr (k.symm.trans e)))
    exact j (.inr k)

private def swap := Term.c ▹ .identity

private theorem at_swap (x : Term) (a : Behavior) :
    denote (swap ▹ x) ⬝ a = a ⬝ denote x :=
  (Algebra.c_apply (denote .identity) (denote x) a).trans
    (congrArg (fun f => f ⬝ denote x) (Algebra.identity_apply a))

/-- In the flat order BOT is below TOP, but passing them to the same
function need not give comparable results. The function sends x to
the operation of applying its input to x. -/
private theorem obstruction :
    ¬ Local Head.rules [.le swap swap,.le .bottom .top]
      (.le (swap ▹ .bottom) (swap ▹ .top)) := by
  intro d
  have extra : Model flat ([Claim.le swap swap,.le .bottom .top].map assume) := by
    intro c m σ _
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact Or.inl rfl
    exact Or.inr top
  have bad := Realize.replay _ (Realize.append _ model extra) d
  apply Behavior.bot_ne_top
  rcases bad with e|e
  · have i := congrArg (fun f : Behavior => f ⬝ denote .identity) e
    rw [at_swap,at_swap,Algebra.identity_apply,Algebra.identity_apply,bot,top] at i
    exact i
  have i := congrArg (fun f : Behavior => f ⬝ (denote .k ⬝ BOT)) e
  rw [at_swap,k_apply] at i
  exact i.trans (Behavior.top_apply _)

/-- Simultaneous monotonicity of application, on the standard four slots. -/
def monotone : Law := simultaneous (n := 2) (.app (.var 0) (.var 1))

theorem changes : ¬ Conservative Head.rules [monotone.family] := by
  intro h
  let σ : Nat → Term := fun i => if i < 2 then swap else if i = 2 then .bottom else .top
  exact obstruction (iff_local.mp h _ (.head _) σ .forward)

end Argument

end Hstar.KernelRun.Native
