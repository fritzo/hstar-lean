module

public import Hstar.KernelRun.Accelerate
import Hstar.Oracle.CompletedOrder

/-! # An exact quotient for export to signed rules

Fix the parameter interface. Two rules are interchangeable as generators of
ground syntax exactly when folding closed applications gives the same rule.
Two ground substitutions suffice to witness the entire distinction.
For signed consequences the exact criterion is mutual local derivability.
Replacing terms by provably equal representatives has one further test
when a contrapositive can discharge two formerly distinct premises.
-/

@[expose] public section
namespace Hstar.KernelRun.Native

open Observation.Completion.Reflection.Work
open KernelQuote
local infixl:70 " ▹ " => Term.app

/-- Keep the maximal closed subterms as single constants. -/
def closedApp : Open → Open → Open
  | .const f, .const x => .const (f ▹ x)
  | f, x => .app f x

def compact : Open → Open
  | .var i => .var i
  | .const t => .const t
  | .app f x => closedApp (compact f) (compact x)

theorem compact_eval (e : Open) (σ : Nat → Term) : (compact e).eval σ = e.eval σ := by
  induction e with
  | var | const => rfl
  | app f x i j =>
    rw [compact,Expr.eval,← i,← j]
    cases compact f <;> cases compact x <;> rfl

/- The probes are proof devices only. Every variable is S in the first run
and has a distinct application at its root in the second. A closed subtree
appears unchanged both times. -/
private def plain (_ : Nat) := Term.s
private def mark (i : Nat) := Term.j ▹ natural.term i

private def recover : Term → Term → Open
  | .s, .app .j t => .var (((Codec.unquoteTree t).bind natural.read).getD 0)
  | .app f x, .app g y => closedApp (recover f g) (recover x y)
  | t, _ => .const t

private theorem recover_const (t : Term) : recover t t = .const t := by
  induction t with
  | s | k | j => rfl
  | app f x i j => rw [recover,i,j]; rfl

private theorem recover_eval (e : Open) :
    recover (e.eval plain) (e.eval mark) = compact e := by
  induction e with
  | var i =>
    have h : Codec.unquoteTree (natural.term i) = some (natural.put i) :=
      (Codec.unquoteTree_iff ..).mpr rfl
    simp only [Expr.eval,plain,mark,recover,h,Option.bind_some,Codec.back,Option.getD_some,compact]
  | const t => exact recover_const t
  | app f x i j => rw [Expr.eval,Expr.eval,recover,i,j,compact]

theorem compact_iff (f g : Open) :
    compact f = compact g ↔ ∀ σ, f.eval σ = g.eval σ := by
  constructor
  · intro h σ
    rw [← compact_eval f,← compact_eval g,h]
  intro h
  rw [← recover_eval f,← recover_eval g,h plain,h mark]

def Atom.compact : Atom → Atom
  | .eq a b => .eq (Native.compact a) (Native.compact b)
  | .le a b => .le (Native.compact a) (Native.compact b)
  | .nle a b => .nle (Native.compact a) (Native.compact b)
  | .yes k a => .yes k (Native.compact a)
  | .no k a => .no k (Native.compact a)

theorem Atom.compact_eval (a : Atom) (σ : Nat → Term) :
    a.compact.eval σ = a.eval σ := by
  cases a <;> simp only [compact,eval,Native.compact_eval]

private theorem Atom.recover {a b : Atom} (i : a.eval plain = b.eval plain)
    (j : a.eval mark = b.eval mark) : a.compact = b.compact := by
  cases a <;> cases b <;> simp_all only [Atom.eval,Atom.compact,Claim.eq.injEq,
    Claim.le.injEq,Claim.nle.injEq,Claim.yes.injEq,Claim.no.injEq,← recover_eval]
  all_goals contradiction

def Law.compact (c : Law) : Law := ⟨c.inputs.map Atom.compact,c.output.compact⟩

theorem Law.compact_family (c : Law) : c.compact.family = c.family := by
  funext σ
  simp only [compact,family,List.map_map,Function.comp_def,Atom.compact_eval]

private theorem recover_inputs {xs ys : List Atom}
    (i : xs.map (Atom.eval plain) = ys.map (Atom.eval plain))
    (j : xs.map (Atom.eval mark) = ys.map (Atom.eval mark)) :
    xs.map Atom.compact = ys.map Atom.compact := by
  induction xs generalizing ys with
  | nil => simpa using congrArg (List.map Atom.compact) (List.map_eq_nil_iff.mp i.symm).symm
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons b ys =>
      obtain ⟨p,q⟩ := List.cons.inj i
      obtain ⟨r,s⟩ := List.cons.inj j
      rw [List.map_cons,List.map_cons,Atom.recover p r,ih q s]

theorem Law.compact_iff (c d : Law) :
    c.compact = d.compact ↔ c.family = d.family := by
  constructor
  · intro h
    rw [← c.compact_family,← d.compact_family,h]
  intro h
  have i := congrFun h plain
  have j := congrFun h mark
  exact congrArg₂ Law.mk (recover_inputs (congrArg Rule.inputs i) (congrArg Rule.inputs j))
    (Atom.recover (congrArg Rule.output i) (congrArg Rule.output j))

/-! ## Equality of consequences in all future extensions -/

open Signed

/-- Observations are all signed deductions after adjoining either collection
to a theory containing the background. -/
def Interchangeable (s a b : Bundle) :=
  ∀ t, s ⊆ t → ∀ p, Proves (t ++ a) p ↔ Proves (t ++ b) p

private theorem eliminate_right {s a b : Bundle} (h : Interchangeable s a b) :
    Conservative (s ++ a) b := by
  intro t i p
  have j : s ⊆ t := fun _ m => i (List.mem_append_left _ m)
  rw [← h t j p]
  exact ⟨Signed.lift (by
    intro c m
    rcases List.mem_append.mp m with m|m
    · exact m
    exact i (List.mem_append_right _ m)),Signed.lift (fun _ m => List.mem_append_left _ m)⟩

/-- A local derivation in each direction, including every usable contrapositive,
characterizes the coarsest identification preserving these observations. -/
theorem interchangeable_iff (s a b : Bundle) :
    Interchangeable s a b ↔ Eliminates (s ++ a) b ∧ Eliminates (s ++ b) a := by
  rw [← iff_local,← iff_local]
  constructor
  · intro h
    exact ⟨eliminate_right h,eliminate_right (fun t i p => (h t i p).symm)⟩
  intro h t i p
  have j (w : Bundle) : s ++ w ⊆ t ++ w :=
    fun _ m => List.mem_append.mpr ((List.mem_append.mp m).imp_left fun k => i k)
  refine ⟨fun e => (h.2 _ (j b) p).mp (Signed.lift ?_ e),
          fun e => (h.1 _ (j a) p).mp (Signed.lift ?_ e)⟩
  all_goals
    intro c m
    exact List.mem_append.mpr ((List.mem_append.mp m).imp_left fun k => List.mem_append_left _ k)

/-- Test an extension with ground hypotheses in the original language. -/
def assertion (p : Claim) : Law :=
  ⟨[],match p with
    | .eq x y => .eq (.const x) (.const y)
    | .le x y => .le (.const x) (.const y)
    | .nle x y => .nle (.const x) (.const y)
    | .yes k x => .yes k (.const x)
    | .no k x => .no k (.const x)⟩

private theorem assertion_family (p : Claim) : (assertion p).family = assume p := by
  cases p <;> rfl

/-- Every question is a single non-inclusion between ordinary finite programs. -/
def probe (s a : List Law) (xs : List Claim) (p : Claim) :=
  lookup (s ++ xs.map assertion ++ a) p

theorem probe_iff (s a : List Law) (xs : List Claim) (p : Claim) :
    Proves Head.rules (probe s a xs p) ↔
      Proves (base s ++ xs.map assume ++ base a) p := by
  rw [probe,Native.reflect (List.Subset.refl _) Head.certified]
  simp only [base,List.map_append,List.map_map,Function.comp_def,assertion_family]

private theorem transfer {s a b : Bundle}
    (h : ∀ xs : List Claim, ∀ p, Proves (s ++ xs.map assume ++ b) p →
      Proves (s ++ xs.map assume ++ a) p) : Eliminates (s ++ a) b := by
  intro c m σ xs p d
  have e := native (w := b) (s := s ++ xs.map assume ++ b)
    (fun _ j => List.mem_append_right _ j) c m σ d
    (fun _ j => Signed.lift (fun _ k => List.mem_append_left _ k) (given s j))
  apply Signed.lift _ (h xs p e)
  intro x j
  simp only [List.mem_append] at *
  exact j.elim (fun y => y.elim (fun k => .inl (.inl k)) Or.inr) (fun k => .inl (.inr k))

/-- No quantification over future rules is needed to distinguish extensions.
Even the observing theory can be held fixed at the nine computation rules. -/
theorem probes_iff (s a b : List Law) :
    Interchangeable (base s) (base a) (base b) ↔ ∀ xs p,
      (Proves Head.rules (probe s a xs p) ↔ Proves Head.rules (probe s b xs p)) := by
  simp only [probe_iff]
  constructor
  · intro e xs
    exact e _ (fun _ j => List.mem_append_left _ j)
  intro e
  exact (interchangeable_iff ..).mpr
    ⟨transfer fun xs p => (e xs p).mpr,transfer fun xs p => (e xs p).mp⟩

/-- Verify a sequence of additions. Earlier shortcuts may be used in every
later certificate. The base can itself contain arbitrary signed clauses. -/
def validateSeries (prove : List Law → Law → List QuotedTree) (l : List Law) : List Law → Bool
  | [] => true
  | c :: cs => validate l c.plans (prove l c) && validateSeries prove (l ++ [c]) cs

theorem admit_series {prove : List Law → Law → List QuotedTree} {l cs : List Law}
    (h : validateSeries prove l cs = true) : Conservative (base l) (base cs) := by
  induction cs generalizing l with
  | nil => intro t _ p; simp [base]
  | cons c cs ih =>
    rw [validateSeries,Bool.and_eq_true] at h
    have step := ih h.2
    rw [base,List.map_append] at step
    exact (admit_rule h.1).compose step

/-- Any subset of the verified series can be installed on its own. -/
theorem admit_member {s w : Bundle} (h : Conservative s w) {c : Family} (m : c ∈ w) :
    Conservative s [c] := by
  apply iff_local.mpr
  intro a e
  cases List.mem_singleton.mp e
  exact iff_local.mp h _ m

/-! ## Replacing subterms by provably equal representatives -/

namespace Rewrite

/-- Apply one choice of representative to both sides of every literal.
The choice is made on ground terms, after the parameters have been supplied. -/
def atom (f : Term → Term) : Claim → Claim
  | .eq x y => .eq (f x) (f y)
  | .le x y => .le (f x) (f y)
  | .nle x y => .nle (f x) (f y)
  | .yes k x => .yes k (f x)
  | .no k x => .no k (f x)

def rule (f : Term → Term) (c : Family) : Family := fun σ =>
  ⟨(c σ).inputs.map (atom f),atom f (c σ).output⟩

variable {f : Term → Term} {s t : Bundle} {p q : Claim} {c : Family}

private theorem flip (f : Term → Term) (h : Opposite p q) :
    Opposite (atom f p) (atom f q) := by
  cases h <;> constructor

private theorem unflip (h : Opposite (atom f p) q) :
    ∃ r, Opposite p r ∧ q = atom f r := by
  cases p <;> simp only [atom] at h <;> cases h <;> exact ⟨_,by constructor,rfl⟩

theorem transport (e : ∀ x, Proves s (.eq x (f x))) (p : Claim) :
    Proves s p ↔ Proves s (atom f p) := by
  cases p with
  | eq x y =>
    exact ⟨fun h => .trans (.symm (e x)) (.trans h (e y)),
           fun h => .trans (e x) (.trans h (.symm (e y)))⟩
  | le x y => exact ⟨fun h => .le h (e x) (e y),fun h => .le h (.symm (e x)) (.symm (e y))⟩
  | nle x y => exact ⟨fun h => .nle h (e x) (e y),fun h => .nle h (.symm (e x)) (.symm (e y))⟩
  | yes k x => exact ⟨fun h => .yes h (e x),fun h => .yes h (.symm (e x))⟩
  | no k x => exact ⟨fun h => .no h (e x),fun h => .no h (.symm (e x))⟩

/-- Rewriting preserves at least the old deductions, even after adding new rules. -/
theorem preserve (e : ∀ x, Proves t (.eq x (f x))) (c : Family) {p : Claim}
    (h : Proves (t ++ [c]) p) : Proves (t ++ [rule f c]) p := by
  have i : t ⊆ t ++ [rule f c] := fun _ m => List.mem_append_left _ m
  have m : rule f c ∈ t ++ [rule f c] := List.mem_append_right _ (.head _)
  have eqv := transport (f := f) (fun x => Signed.lift i (e x))
  refine Signed.replay ((native i).append ?_) h
  intro b j σ xs y d k
  cases List.mem_singleton.mp j
  apply (eqv y).mpr
  cases d with
  | forward =>
    apply Proves.fire m σ
    intro a n
    obtain ⟨z,u,rfl⟩ := List.mem_map.mp n
    exact (eqv z).mp (k z u)
  | @reverse p q u a b r =>
    refine .contra m σ (flip f a) (flip f b) (List.mem_map_of_mem r)
      ((eqv u).mp (k u (.head _))) ?_
    intro z n ne
    obtain ⟨x,j,rfl⟩ := List.mem_map.mp n
    exact (eqv x).mp (k x (.tail _ (List.mem_filter.mpr
      ⟨j,bne_iff_ne.mpr fun h => ne (congrArg (atom f) h)⟩)))

/-- Only collisions at a reversible premise require a new local proof.
Discharge all premises with the same representative at once. -/
def Safe (s : Bundle) (c : Family) (f : Term → Term) :=
  ∀ σ, ∀ {p q u}, Opposite p q → Opposite (c σ).output u → p ∈ (c σ).inputs →
    (∃ r ∈ (c σ).inputs, r ≠ p ∧ atom f r = atom f p) →
    Local (s ++ [c]) (u :: (c σ).inputs.filter (fun x => atom f x != atom f p)) q

private theorem necessary (e : ∀ x, Proves s (.eq x (f x)))
    (h : Interchangeable s [c] [rule f c]) : Safe s c f := by
  intro σ p q u a b m _
  let xs := u :: (c σ).inputs.filter (fun x => atom f x != atom f p)
  have i : s ++ [c] ⊆ (s ++ [c]) ++ xs.map assume := fun _ j => List.mem_append_left _ j
  have eqv := transport (f := f) (fun x =>
    Signed.lift i (Signed.lift (fun _ j => List.mem_append_left _ j) (e x)))
  apply (eqv q).mpr
  apply ((interchangeable_iff ..).mp h).1.handles i _ (.head _) σ
    (.reverse (flip f a) (flip f b) (List.mem_map_of_mem m))
  intro z j
  rcases List.mem_cons.mp j with rfl|j
  · exact (eqv u).mp (given _ (.head _))
  obtain ⟨k,n⟩ := List.mem_filter.mp j
  obtain ⟨x,r,rfl⟩ := List.mem_map.mp k
  exact (eqv x).mp (given _ (.tail _ (List.mem_filter.mpr ⟨r,n⟩)))

/-- An exact test for preserving all consequences of a rule under replacement
by provably equal terms. No injectivity is needed for conclusions or for
premises which cannot be discharged in reverse. -/
theorem safe_iff (e : ∀ x, Proves s (.eq x (f x))) :
    Safe s c f ↔ Interchangeable s [c] [rule f c] := by
  refine ⟨?_,necessary e⟩
  intro h t i p
  have j : t ⊆ t ++ [c] := fun _ m => List.mem_append_left _ m
  have m : c ∈ t ++ [c] := List.mem_append_right _ (.head _)
  have eqv := transport (f := f) (fun x => Signed.lift j (Signed.lift i (e x)))
  refine ⟨preserve (f := f) (fun x => Signed.lift i (e x)) c,Signed.replay ((native j).append ?_)⟩
  intro r n σ xs y d k
  cases List.mem_singleton.mp n
  cases d with
  | forward =>
    exact (eqv _).mp (.fire m σ fun x r => (eqv x).mpr (k _ (List.mem_map_of_mem r)))
  | @reverse a b u ha hb r =>
    obtain ⟨z,mem,rfl⟩ := List.mem_map.mp r
    obtain ⟨q,hq,rfl⟩ := unflip ha
    obtain ⟨v,hv,rfl⟩ := unflip (p := (c σ).output) hb
    have hv' := (eqv v).mpr (k _ (.head _))
    have rest (x) (n : x ∈ (c σ).inputs) (ne : atom f x ≠ atom f z) :
        Proves (t ++ [c]) x := (eqv x).mpr (k _ (.tail _
          (List.mem_filter.mpr ⟨List.mem_map_of_mem n,bne_iff_ne.mpr ne⟩)))
    apply (eqv q).mp
    by_cases col : ∃ x ∈ (c σ).inputs, x ≠ z ∧ atom f x = atom f z
    · refine Signed.discharge ?_ (h σ hq hv mem col) ?_
      · intro x u
        exact List.mem_append.mpr ((List.mem_append.mp u).imp_left fun a => i a)
      intro x u
      rcases List.mem_cons.mp u with rfl|u
      · exact hv'
      obtain ⟨n,ne⟩ := List.mem_filter.mp u
      exact rest x n (bne_iff_ne.mp ne)
    exact .contra m σ hq hv mem hv' fun x n ne => rest x n fun a => col ⟨x,n,ne,a⟩

end Rewrite

/-! ## Why provable equality in a premise needs care -/

namespace Collision
open Observation.Completion (app)
local notation "TOP" => Term.top
local notation "BOT" => Term.bottom

/-- Replacing the second of two strictness tests can change the reverse rule. -/
def test (x : Term) : Family :=
  ground ⟨[.yes .strict TOP,.yes .strict x],.le TOP BOT⟩

private def Binary : Claim → Prop
  | .yes .. | .no .. => False
  | _ => True

private theorem binary {c : Family} (m : c ∈ Head.rules) (σ : Nat → Term) :
    Binary (c σ).output ∧ ∀ p ∈ (c σ).inputs, Binary p := by
  simp only [Head.rules,Head.extra,Spine.rules,List.mem_append,List.mem_cons,List.not_mem_nil,
    or_false] at m
  rcases m with (rfl|rfl|rfl|rfl) | (rfl|rfl|rfl|rfl|rfl) <;>
    simp [Binary,Spine.subst,Spine.konst,Spine.mono,Spine.separate,Head.topRule,
      Head.botRule,Head.joinL,Head.joinR,Head.weaken,ground,one,two]

private theorem blocked {x : Term} (ne : x ≠ TOP) {p : Claim}
    (d : Proves (Head.rules ++ [test x]) p) : Binary p := by
  induction d with
  | refl | symm | trans | ap | le | nle => trivial
  | yes _ _ i _ | no _ _ i _ => exact i
  | fire m σ _ _ =>
    rcases List.mem_append.mp m with i|i
    · exact (binary i σ).1
    cases List.mem_singleton.mp i
    trivial
  | @contra c m σ a b _ e _ u _ _ _ ih =>
    rcases List.mem_append.mp m with i|i
    · have k := (binary i σ).2 _ u
      cases e <;> exact k
    cases List.mem_singleton.mp i
    change a ∈ [Claim.yes .strict TOP,.yes .strict x] at u
    rcases List.mem_cons.mp u with rfl|i
    · exact (show False from ih _ (.tail _ (.head _)) (fun h => ne (Claim.yes.inj h).2)).elim
    cases List.mem_singleton.mp i
    exact (show False from ih _ (.head _) (fun h => ne (Claim.yes.inj h.symm).2)).elim

private theorem exposed : Proves (Head.rules ++ [test TOP]) (.no .strict TOP) := by
  have h : Proves Head.rules (.nle TOP BOT) :=
    .fire (c := Spine.separate) (Head.basic (List.Subset.refl _) (by simp [Spine.rules]))
      (fun _ => TOP) (fun _ i => nomatch i)
  refine .contra (c := test TOP) (List.mem_append_right _ (.head _)) (fun _ => TOP)
    .yes .le (.head _) (Signed.lift (fun _ m => List.mem_append_left _ m) h) ?_
  intro p m n
  exact (n (by simpa [test,ground] using m)).elim

/-- Both presentations are valid. The first premise is always false. -/
theorem sound (x : Term) : Certified (Head.rules ++ [test x]) := by
  apply Head.certified.append
  intro c m σ h
  cases List.mem_singleton.mp m
  have e := List.forall_iff_forall_mem.mp h _ (.head _)
  change app (Observation.Completion.DataTerms.value TOP)
    (Observation.Completion.DataTerms.value BOT) = Observation.Completion.DataTerms.value BOT at e
  rw [Observation.Completion.Reflection.Merge.value_top,Observation.Completion.DataTerms.value_bot,
    Observation.Completion.top_apply] at e
  exact (Observation.Behavior.bot_ne_top (Observation.Completion.embedding.injective e.symm)).elim

/-- Contracting a repeated premise can enable a contrapositive, even when the
original premises differ only by an application of the identity function. -/
theorem distinct :
    Proves Head.rules (.eq (.identity ▹ TOP) TOP) ∧
    ¬ Interchangeable Head.rules [test (.identity ▹ TOP)] [test TOP] := by
  refine ⟨Spine.reduce (Head.basic (List.Subset.refl _)) (identity_apply _),fun h => ?_⟩
  exact blocked (x := .identity ▹ TOP) (by decide)
    ((h Head.rules (List.Subset.refl _) _).mpr exposed)

end Collision

/-! ## Eliminating an intermediate signed fact -/

namespace Cut

/-- The second rule consumes the output of the first as an extra premise. -/
def consume (a b : Family) : Family := fun σ =>
  ⟨(a σ).output :: (b σ).inputs,(b σ).output⟩

def shortcut (a b : Family) : Family := fun σ =>
  ⟨(a σ).inputs ++ (b σ).inputs,(b σ).output⟩

/-- For a reversible intermediate fact, only premises shared across
both steps can require a new proof when the two steps are fused. -/
theorem conservative_iff {s : Bundle} {a b : Family} (i : a ∈ s) (j : consume a b ∈ s)
    (flip : ∀ σ, ∃ v, Opposite (a σ).output v) :
    Conservative s [shortcut a b] ↔
      ∀ σ, ∀ {p q u}, Opposite p q → Opposite (b σ).output u →
        p ∈ (a σ).inputs → p ∈ (b σ).inputs →
        Local s (u :: ((a σ).inputs ++ (b σ).inputs).filter (· != p)) q := by
  rw [iff_local]
  constructor
  · intro e σ p q u h k m _
    exact e _ (.head _) σ (.reverse h k (List.mem_append_left _ m))
  intro e c l σ xs y d
  cases List.mem_singleton.mp l
  cases d with
  | forward =>
    refine .fire (c := consume a b) (List.mem_append_left _ j) σ ?_
    intro x r
    rcases List.mem_cons.mp r with rfl|r
    · exact .fire (List.mem_append_left _ i) σ fun _ m => given _ (List.mem_append_left _ m)
    exact given _ (List.mem_append_right _ r)
  | @reverse p q u h k m =>
    let t := s ++ (u :: ((a σ).inputs ++ (b σ).inputs).filter (· != p)).map assume
    have ia : a ∈ t := List.mem_append_left _ i
    have ib : consume a b ∈ t := List.mem_append_left _ j
    have neg : Proves t u := given _ (.head _)
    have left (x) (r : x ∈ (a σ).inputs) (n : x ≠ p) : Proves t x :=
      given _ (.tail _ (List.mem_filter.mpr ⟨List.mem_append_left _ r,bne_iff_ne.mpr n⟩))
    have right (x) (r : x ∈ (b σ).inputs) (n : x ≠ p) : Proves t x :=
      given _ (.tail _ (List.mem_filter.mpr ⟨List.mem_append_right _ r,bne_iff_ne.mpr n⟩))
    by_cases ha : p ∈ (a σ).inputs
    · by_cases hb : p ∈ (b σ).inputs
      · exact e σ h k ha hb
      obtain ⟨v,hv⟩ := flip σ
      refine .contra ia σ h hv ha (.contra ib σ hv k (.head _) neg ?_) left
      intro x r ne
      have rb := (List.mem_cons.mp r).resolve_left ne
      exact right x rb fun z => hb (z ▸ rb)
    have hb := (List.mem_append.mp m).resolve_left ha
    refine .contra ib σ h k (.tail _ hb) neg ?_
    intro x r ne
    rcases List.mem_cons.mp r with rfl|r
    · exact .fire ia σ fun z w => left z w fun u => ha (u ▸ w)
    exact right x r ne

end Cut

end Hstar.KernelRun.Native
