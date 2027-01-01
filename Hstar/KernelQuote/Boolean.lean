module

public import Hstar.ExprQuotient
public import Hstar.KernelQuote.Verifier
import Hstar.KernelQuote.Action
import Hstar.TopSequential
import Mathlib.Computability.Halting

/-! # Limits on literal Boolean values and functions

A computable translation matching both ordinary selectors on settled machine
outputs must sometimes erase the distinction between a question and its
negation. Keeping the equivalence class and reading a partial selector from
it avoids this collision.
-/

@[expose] public section

namespace Hstar.KernelQuote.Boolean
open Observation (Behavior)
open Observation.Behavior
open PartrecCompiler
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ◇ " => Observation.Behavior.app
local infixl:70 " ▹ " => Term.app
local notation "T" => (val Term.k)
local notation "F" => (val (Term.k ▹ Term.identity))
local notation "TOP" => (Top.top : Behavior)

/-- Every non-bottom program responds to a probe on at least one side. -/
theorem cover (f : Behavior) (h : f ≠ ⊥) :
    f ◇ TOP ◇ ⊥ ≠ ⊥ ∨ f ◇ ⊥ ◇ TOP ≠ ⊥ := by
  have a := top_sequential f TOP TOP ⊥ ⊥ TOP TOP (Or.inr rfl) (Or.inr rfl)
    (app_top_ne_bot (app_top_ne_bot (app_top_ne_bot (app_top_ne_bot h))))
  simp only [applyList] at a
  rcases a with k | ⟨_,k⟩ | ⟨_,k⟩
  · left
    intro he
    have l : f ◇ ⊥ ◇ ⊥ = ⊥ :=
      le_bot_iff.mp ((app_mono (app_mono le_rfl bot_le) le_rfl).trans he.le)
    exact k (by rw [l,bot_apply,bot_apply])
  · left
    intro he
    rw [he,bot_apply,bot_apply] at k
    exact Behavior.bot_ne_top k
  right
  intro he
  rw [he,bot_apply,bot_apply] at k
  exact Behavior.bot_ne_top k

/-- Partial recursive machines. We only run them on input zero. -/
abbrev Machine := Nat.Partrec.Code
open Nat.Partrec.Code (eval fixed_point₂)

/-- Race two positive observations and output the value that contradicts
the winning observation. At the fixed point neither observation can win. -/
private theorem diagonal {L R : Machine → Prop} (l : REPred L) (r : REPred R)
    (zero : ∀ c, 0 ∈ eval c 0 → ¬R c) (one : ∀ c, 1 ∈ eval c 0 → ¬L c) :
    ∃ c, ¬L c ∧ ¬R c := by
  unfold REPred at l r
  obtain ⟨k,hk,s⟩ := Partrec.merge' (l.map (Computable.const (1 : ℕ)).to₂)
    (r.map (Computable.const (0 : ℕ)).to₂)
  obtain ⟨c,hc⟩ := fixed_point₂ (f := fun m _ => k m) (hk.comp Computable.fst).to₂
  have e : eval c 0 = k c := congrFun hc 0
  have nd : ¬ (k c).Dom := by
    intro hd
    obtain ⟨n,mem⟩ := Part.dom_iff_mem.mp hd
    have ev : n ∈ eval c 0 := by rwa [e]
    rcases (s c).1 n mem with h | h
    · obtain ⟨_,u,rfl⟩ := (Part.mem_map_iff _).mp h
      exact one c ev (Part.mem_assert_iff.mp u).choose
    obtain ⟨_,u,rfl⟩ := (Part.mem_map_iff _).mp h
    exact zero c ev (Part.mem_assert_iff.mp u).choose
  refine ⟨c,fun hl => nd ((s c).2.mpr (.inl ?_)),fun hr => nd ((s c).2.mpr (.inr ?_))⟩
  · exact ⟨hl,trivial⟩
  exact ⟨hr,trivial⟩

/-- Computability is required of the generated finite syntax. -/
def ComputableFamily (p : Machine → Term) := Computable fun c => encodeTerm (p c)

private theorem probe {p : Machine → Term} (hp : ComputableFamily p) (a b : Term) :
    REPred fun c => val (p c) ◇ val a ◇ val b ≠ ⊥ := by
  have step {q : Machine → Term} (h : ComputableFamily q) (z : Term) :
      ComputableFamily fun c => q c ▹ z := by
    exact (Primrec.nat_add.to_comp.comp (Primrec₂.natPair.to_comp.comp
      h (Computable.const (encodeTerm z))) (Computable.const 3))
  have hh : REPred fun c => ConvergesCode (encodeTerm (p c ▹ a ▹ b)) :=
    Partrec.comp convergence_re (step (step hp a) b)
  refine hh.of_eq fun c => ?_
  let t := p c ▹ a ▹ b
  suffices ConvergesCode (encodeTerm t) ↔ val t ≠ ⊥ from this
  rw [Behavior.denote_eq, ← Behavior.converges_iff_ne_bot]
  exact ⟨fun ⟨_,h,k⟩ => encodeTerm_injective h ▸ k, fun k => ⟨_,rfl,k⟩⟩

private theorem probes {p : Machine → Term} (hp : ComputableFamily p) :
    (REPred fun c => val (p c) ◇ TOP ◇ ⊥ ≠ ⊥) ∧
    (REPred fun c => val (p c) ◇ ⊥ ◇ TOP ≠ ⊥) := by
  simpa only [denote_top,denote_bottom] using
    And.intro (probe hp .top .bottom) (probe hp .bottom .top)

private theorem yes (x y : Behavior) : T ◇ x ◇ y = x := k_apply _ _
private theorem no (x y : Behavior) : F ◇ x ◇ y = y := by
  change T ◇ val .identity ◇ x ◇ y = y
  rw [k_apply,Behavior.identity_apply]

private theorem union {L R : Machine → Prop} (l : REPred L) (r : REPred R) :
    REPred fun c => L c ∨ R c := by
  unfold REPred at l r
  obtain ⟨k,hk,s⟩ := Partrec.merge' l r
  refine hk.dom_re.of_eq fun c => (s c).2.trans ?_
  exact or_congr ⟨fun a => a.1,fun h => ⟨h,trivial⟩⟩ ⟨fun a => a.1,fun h => ⟨h,trivial⟩⟩

/-- Even separately compiled opposite questions must coincide somewhere.
Only settled outputs constrain their translations. -/
theorem collapse (p q : Machine → Term) (hp : ComputableFamily p) (hq : ComputableFamily q)
    (zero : ∀ c, 0 ∈ eval c 0 → val (p c) = T ∧ val (q c) = F)
    (one : ∀ c, 1 ∈ eval c 0 → val (p c) = F ∧ val (q c) = T) :
    ∃ c, val (p c) = ⊥ ∧ val (q c) = ⊥ := by
  obtain ⟨l,r⟩ := probes hp
  obtain ⟨u,v⟩ := probes hq
  have a (c : Machine) (h : 0 ∈ eval c 0) :
      ¬ (val (p c) ◇ ⊥ ◇ TOP ≠ ⊥ ∨ val (q c) ◇ TOP ◇ ⊥ ≠ ⊥) := by
    rw [(zero c h).1,(zero c h).2,yes,no]
    simp
  have b (c : Machine) (h : 1 ∈ eval c 0) :
      ¬ (val (p c) ◇ TOP ◇ ⊥ ≠ ⊥ ∨ val (q c) ◇ ⊥ ◇ TOP ≠ ⊥) := by
    rw [(one c h).1,(one c h).2,no,yes]
    simp
  obtain ⟨c,hl,hr⟩ := diagonal (union l v) (union r u) a b
  refine ⟨c,?_,?_⟩
  · by_contra hn
    exact (cover _ hn).elim (fun h => hl (.inl h)) (fun h => hr (.inl h))
  by_contra hn
  exact (cover _ hn).elim (fun h => hr (.inr h)) (fun h => hl (.inr h))

/-- Compositional Boolean equality alone makes the collision fatal. The
operation can be any function of the two behaviors, even a discontinuous one. -/
theorem no_comparison (p q : Machine → Term) (hp : ComputableFamily p) (hq : ComputableFamily q)
    (zero : ∀ c, 0 ∈ eval c 0 → val (p c) = T ∧ val (q c) = F)
    (one : ∀ c, 1 ∈ eval c 0 → val (p c) = F ∧ val (q c) = T)
    (compare : Behavior → Behavior → Behavior)
    (same : ∀ c, compare (val (p c)) (val (p c)) = T)
    (opposite : ∀ c, compare (val (p c)) (val (q c)) = F) : False := by
  obtain ⟨c,hp',hq'⟩ := collapse p q hp hq zero one
  have bad := opposite c
  rw [← hp'.trans hq'.symm,same] at bad
  have h := congrArg (fun f => f ◇ ⊥ ◇ TOP) bad
  rw [yes,no] at h
  exact Behavior.bot_ne_top h

/-- The weaker requirement of never diverging already fails for one family. -/
theorem forced_bottom (p : Machine → Term) (hp : ComputableFamily p)
    (zero : ∀ c, 0 ∈ eval c 0 → val (p c) = T)
    (one : ∀ c, 1 ∈ eval c 0 → val (p c) = F) :
    ∃ c, val (p c) = ⊥ := by
  obtain ⟨l,r⟩ := probes hp
  obtain ⟨c,hl,hr⟩ := diagonal l r
    (fun c h k => k (by rw [zero c h,yes]))
    (fun c h k => k (by rw [one c h,no]))
  refine ⟨c,?_⟩
  by_contra hn
  exact (cover _ hn).elim hl hr

/-! ## Equality of total Boolean functions on the natural numbers -/

/-- A total Boolean function. Its argument bounds a finite simulation. -/
def bounded (c : Machine) (n : Nat) := (Nat.Partrec.Code.evaln n c 0).isSome

theorem zero_iff (c : Machine) : (∀ n, bounded c n = false) ↔ ¬ (eval c 0).Dom := by
  rw [Part.dom_iff_mem]
  simp only [Nat.Partrec.Code.evaln_complete]
  constructor
  · rintro h ⟨a,n,k⟩
    have e := h n
    rw [bounded,Option.mem_def.mp k] at e
    contradiction
  intro h n
  unfold bounded
  cases k : Nat.Partrec.Code.evaln n c 0 with
  | none => rfl
  | some a => exact (h ⟨a,n,k⟩).elim

/-- A sound enumerable proof search misses some true equality to zero.
This quantifies over proof searches, without assuming soundness of Lean. -/
theorem missed {P : Machine → Prop} (eff : REPred P)
    (sound : ∀ c, P c → ∀ n, bounded c n = false) :
    ∃ c, (∀ n, bounded c n = false) ∧ ¬ P c := by
  by_contra bad
  apply ComputablePred.halting_problem_not_re 0
  refine eff.of_eq fun c => (Iff.intro (sound c) ?_).trans (zero_iff c)
  intro h
  by_contra k
  exact bad ⟨c,h,k⟩

/-- A graph on just the literal inputs is insufficient if semantic
equality must imply provability. Even an uncomputable translation must
preserve some difference on a nonliteral input. -/
theorem off_domain {P : Machine → Prop} (eff : REPred P)
    (sound : ∀ c, P c → ∀ n, bounded c n = false)
    (p : Machine → Behavior) (z : Behavior) (arg : Nat → Behavior)
    (run : ∀ c n, bounded c n = false → p c ◇ arg n = z ◇ arg n)
    (reflect : ∀ c, p c = z → P c) :
    ∃ c, (∀ n, bounded c n = false) ∧ ¬ P c ∧
      (∀ n, p c ◇ arg n = z ◇ arg n) ∧ ∃ x ∉ Set.range arg, p c ◇ x ≠ z ◇ x := by
  obtain ⟨c,h,k⟩ := missed eff sound
  have e (n : Nat) := run c n (h n)
  have d := mt (reflect c) k
  obtain ⟨x,l⟩ := not_forall.mp (mt Behavior.ext d)
  refine ⟨c,h,k,e,x,?_,l⟩
  rintro ⟨n,rfl⟩
  exact l (e n)

/-- A positive probe accepting zero and rejecting every nonzero function
already forces the obstruction. There is no source proof predicate here. -/
theorem probe_off_domain {p : Machine → Term} (eff : ComputableFamily p)
    (z d : Behavior) (arg : Nat → Behavior)
    (run : ∀ c n, bounded c n = false → val (p c) ◇ arg n = z ◇ arg n)
    (live : d ◇ z ≠ ⊥) (sound : ∀ c, d ◇ val (p c) ≠ ⊥ → ∀ n, bounded c n = false) :
    ∃ c, (∀ n, bounded c n = false) ∧ d ◇ val (p c) = ⊥ ∧
      ∃ x ∉ Set.range arg, val (p c) ◇ x ≠ z ◇ x := by
  let q (c : Machine) := ClosedLambda.termOf d ▹ p c
  have hq : ComputableFamily q := Primrec.nat_add.to_comp.comp
    (Primrec₂.natPair.to_comp.comp (Computable.const _) eff) (Computable.const 3)
  have re : REPred fun c => d ◇ val (p c) ≠ ⊥ := by
    have a := probe hq .top .top
    refine a.of_eq fun c => ?_
    unfold q
    rw [app_value,ClosedLambda.denote_termOf]
    exact ⟨fun k e => k (by rw [e,bot_apply,bot_apply]),
      fun k => by rw [denote_top]; exact app_top_ne_bot (app_top_ne_bot k)⟩
  obtain ⟨c,h,k,_,a⟩ := off_domain re sound (fun c => val (p c)) z arg run
    (fun _ e => e.symm ▸ live)
  exact ⟨c,h,not_not.mp k,a⟩


open Observation.Completion (embed embedding)
open ExprQuotient (classOf matchTerm)

/-- Return a supplied value for a match in the class. -/
def pick (t : QuotedTree) (v : Term) := Term.c ▹ matchTerm t ▹ v

private theorem run {R : QuotedTree → QuotedTree → Prop} {x : QuotedTree} {b : Behavior}
    (hb : embed b = classOf R x) (t : QuotedTree) (v : Term) [Decidable (R x t)] :
    val (pick t v) ◇ b = if R x t then val v else ⊥ := by
  have m := Action.inspect (P := R x) hb t
  rw [Action.match_at] at m
  have flip : val (pick t v) ◇ b = val (matchTerm t) ◇ b ◇ val v := Algebra.c_apply _ _ _
  rw [flip,m]
  split
  · exact Behavior.identity_apply _
  exact bot_apply _

/-- Read two distinguished trees using the first and second selectors. -/
def selectorOf (t f : QuotedTree) := (pick t .k).join (pick f (.app .k .identity))

/-- For an effectively enumerable equivalence, a finite program represents the
classes exactly. Its selector can diverge without identifying the classes. -/
theorem realize {R : QuotedTree → QuotedTree → Prop} (e : Equivalence R)
    (h : KernelQuote.Effective identityTree identityTree R) (t f : QuotedTree) (d : ¬ R t f) :
    ∃ p : Term,
      (∀ x y, val p ◇ quoteTree x = val p ◇ quoteTree y ↔ R x y) ∧
      ∀ x, let b := val (selectorOf t f) ◇ (val p ◇ quoteTree x)
           (R x t → b = T) ∧ (R x f → b = F) ∧
           (¬ R x t → ¬ R x f → b = ⊥) := by
  classical
  obtain ⟨p,k⟩ := Action.classify h
  have a (x : QuotedTree) : embed (val p ◇ quoteTree x) = classOf R x := k x
  refine ⟨p,fun x y => ?_,fun x => ?_⟩
  · rw [← embedding.injective.eq_iff]
    change embed _ = embed _ ↔ _
    rw [a,a,ExprQuotient.classOf_eq_iff e]
  have step : val (selectorOf t f) ◇ (val p ◇ quoteTree x) =
      (if R x t then T else ⊥) ⊔ (if R x f then F else ⊥) := by
    change (val (pick t .k) ⊔ val (pick f (.app .k .identity))) ◇ _ = _
    rw [sup_app,run (a x),run (a x)]
  dsimp only
  rw [step]
  have disjoint (ht : R x t) (hf : R x f) : False := d (e.trans (e.symm ht) hf)
  refine ⟨fun ht => ?_,fun hf => ?_,fun ht hf => by simp [ht,hf]⟩
  · rw [ite_eq_left ht,ite_eq_right (disjoint ht),sup_bot_eq]
  rw [ite_eq_right (fun ht => disjoint ht hf),ite_eq_left hf,bot_sup_eq]

end Hstar.KernelQuote.Boolean
