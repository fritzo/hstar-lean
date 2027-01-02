module

public import Hstar.HOL.Transfer
import Hstar.Oracle.WorkDirectTransfer
import Hstar.Oracle.WorkDirectRead
import Hstar.Oracle.AnnihilatorReplay

/-! # Replacing a closed premise by five-tag syntax

A binary sequent is stored as a proof of a pointwise pair. The new tags
are related by finite deductions in both directions. They need not denote
equal programs.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.HOL.Presentation

open Reflection Work Flat.Spell
open Formal (push)
open FirstOrder (Form Exp syntaxOps fresh)
open DataTerms (value value_app value_comp)
open Hstar.Pomagma.CompletedWorkZ2Ext
open Hstar.Pomagma.CompletedWorkZ2 (ZNEG ZDENY zneg_eq zdeny_apply ZUNC)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

def left (p : Term) := Term.inl ◆ p
def right (f : Term) := Term.inr ◆ f
def test (f : Term) := atom f (.k ▹ .bottom)
def implies (p q : Term) := neg (push p (neg q))

/-- Implication retains the shared implication combinator. -/
def encode {n : ℕ} (v : Fin n → Term) : Form n → Term
  | .eq x (.lit t) => if t = Term.bottom then right (x.run syntaxOps v)
      else atom (x.run syntaxOps v) (.k ▹ t)
  | .eq x y => atom (x.run syntaxOps v) (y.run syntaxOps v)
  | .neg (.meet p (.neg q)) => implies (encode v p) (encode v q)
  | .neg p => left (encode v p)
  | .meet p q => push (encode v p) (encode v q)
  | .all p => deny (neg (encode (fresh v) p))

/-- Only the seven callable set laws are under the existential. -/
def body := FirstOrder.Applying.conditions FirstOrder.Applying.laws
def model := left (deny (encode (fresh Fin.elim0) body))

/-- Each constructor is an inherited sequent rule, with formation represented
by the reflexive sequent. -/
inductive Step : Term → Term → Prop where
  | atom (x y : Term) : Step (Flat.Spell.atom x y) (Flat.Spell.atom x y)
  | zero (x : Term) : Step (right x) (test x)
  | legacy (x : Term) : Step (test x) (right x)
  | source {p q} : Step p q → Step p p
  | target {p q} : Step p q → Step q q
  | trans {p q r} : Step p q → Step q r → Step p r
  | fst {p q} : Step p p → Step q q → Step (push p q) p
  | snd {p q} : Step p p → Step q q → Step (push p q) q
  | pair {p q r} : Step p q → Step p r → Step p (push q r)
  | negative {p q} : Step p q → Step (neg q) (neg p)
  | reject {p q} : Step p q → Step (deny q) (deny p)
  | short {p} : Step p p → Step (neg p) (left p)
  | long {p} : Step p p → Step (left p) (neg p)
  | intro {p} : Step p p → Step p (left (left p))
  | elim {p} : Step p p → Step (left (left p)) p

theorem neg_at (p : Term) : value (neg p) = app ZNEG (value p) := by
  rw [neg_value,zneg_eq]
  rfl

theorem deny_at (p : Term) : value (deny p) = app ZDENY (value p) := by
  rw [deny,zdeny_apply,value_comp,value_comp,value_app]
  have u : value Reflection.Finite.unc = ZUNC := by
    simp only [Reflection.Finite.unc,DataTerms.curry,value_comp,value_app]
    rfl
  rw [u]
  rfl

theorem Step.sound {p q : Term} (h : Step p q) : Z2SEQ (value p) (value q) := by
  induction h with
  | atom => rw [atom_value]; exact z2_seq_refl (z2_form_atom _ _)
  | zero =>
    rw [right,test,value_comp,atom_value,value_app,DataTerms.value_bot]
    exact z2_seq_inr_to_legacy _
  | legacy =>
    rw [right,test,value_comp,atom_value,value_app,DataTerms.value_bot]
    exact z2_seq_legacy_to_inr _
  | source _ i => exact z2_seq_refl i.1
  | target _ i => exact z2_seq_refl i.2.1
  | trans _ _ i j => exact z2_seq_trans i j
  | fst _ _ i j => rw [Reflection.Finite.value_push]; exact z2_seq_left i.1 j.1
  | snd _ _ i j => rw [Reflection.Finite.value_push]; exact z2_seq_right i.1 j.1
  | pair _ _ i j => rw [Reflection.Finite.value_push]; exact z2_seq_pair i j
  | negative _ i => rw [neg_at,neg_at]; exact z2_seq_neg_in i
  | reject _ i => rw [deny_at,deny_at]; exact z2_seq_deny i
  | short _ i => rw [neg_at,left,value_comp]; exact z2_seq_neg_to_inl i.1
  | long _ i => rw [neg_at,left,value_comp]; exact z2_seq_inl_to_neg i.1
  | intro _ i => simp only [left,value_comp]; exact z2_seq_inl_dne_r i.1
  | elim _ i => simp only [left,value_comp]; exact z2_seq_inl_dne_l i.1

def Same (p q : Term) := Step p q ∧ Step q p

namespace Same
variable {p q r u : Term}
theorem trans (a : Same p q) (b : Same q r) : Same p r := ⟨a.1.trans b.1,b.2.trans a.2⟩
theorem symm (a : Same p q) : Same q p := ⟨a.2,a.1⟩
theorem negative (h : Same p q) : Same (neg p) (neg q) := ⟨.negative h.2,.negative h.1⟩
theorem reject (h : Same p q) : Same (deny p) (deny q) := ⟨.reject h.2,.reject h.1⟩
theorem short (h : Same p q) : Same (left p) (neg q) :=
  trans ⟨.long h.1.source,.short h.1.source⟩ h.negative
theorem meet (h : Same p q) (k : Same r u) : Same (push p r) (push q u) :=
  ⟨.pair (.trans (.fst h.1.source k.1.source) h.1) (.trans (.snd h.1.source k.1.source) k.1),
    .pair (.trans (.fst h.2.source k.2.source) h.2) (.trans (.snd h.2.source k.2.source) k.2)⟩
theorem double (h : Step p p) : Same p (neg (neg p)) :=
  trans ⟨h.intro,h.elim⟩ (short (short ⟨h,h⟩))
end Same

theorem conversion {n : ℕ} (v : Fin n → Term) (p : Form n) :
    Same (encode v p) (p.spell v) := by
  induction v,p using encode.induct <;> rw [encode,Form.spell] <;> try assumption
  · split <;> first | exact ⟨.zero _,.legacy _⟩ | exact ⟨.atom ..,.atom ..⟩
  · split <;> first | subst_vars; exact ⟨.zero _,.legacy _⟩ | exact ⟨.atom ..,.atom ..⟩
  · exact ⟨.atom ..,.atom ..⟩
  · rename_i i j
    exact (i.meet j.negative).negative
  · rename_i i
    exact i.short
  · rename_i i j
    exact i.meet j
  · rename_i i
    exact i.negative.reject

theorem model_conversion : Same model base.term := by
  have h := conversion (fresh (Fin.elim0 : Fin 0 → Term)) body
  exact (h.trans (.double h.1.target)).reject.short

theorem model_valid : Z2VALID (value model) :=
  z2_seq_mp model_conversion.2.sound (flat_valid_to_ext (Projection.validity _ |>.mp
    ((proof_iff ..).mp (FirstOrder.claim_iff.mpr base_true))))


/-- The dictionary is deliberately small. Its leaves and the two extra
binary abbreviations all expand into ordinary application trees. -/
inductive Code where
  | hd | tl | box
  | dot (a b : Code)
  | call (a b : Code)
  | zero (a : Code)
  | negative (a : Code)
  | reject (a : Code)
  | atom (a b : Code)
  | both (a b : Code)
  | imp (a b : Code)
  | iff (a b : Code)
  | guard (a b : Code)
  deriving BEq

namespace Code
def expand : Code → Term
  | hd => Formal.first
  | tl => Formal.second
  | box => Term.box
  | dot a b => a.expand ◆ b.expand
  | call a b => Formal.pointwise a.expand b.expand
  | zero a => right a.expand
  | negative a => left a.expand
  | reject a => deny a.expand
  | atom a b => Flat.Spell.atom a.expand b.expand
  | both a b => push a.expand b.expand
  | imp a b => implies a.expand b.expand
  | iff a b => push (implies a.expand b.expand) (implies b.expand a.expand)
  | guard a b =>
    let g := Flat.Spell.atom (Formal.pointwise (Formal.second ◆ a.expand) Formal.first)
      (Term.box ◆ Formal.first)
    deny (neg (implies g b.expand))

def text : Code → String
  | hd => "ZHD"
  | tl => "ZTL"
  | box => "CI"
  | dot hd hd => "ZLEFT"
  | dot tl hd => "ZRIGHT"
  | dot a b => s!"COMP {a.text} {b.text}"
  | call a b => s!"SUBS {a.text} {b.text}"
  | zero a => s!"COMP INR {a.text}"
  | negative a => s!"COMP INL {a.text}"
  | reject a => s!"APP ZDENY {a.text}"
  | atom a b => s!"APP APP ZEQ {a.text} {b.text}"
  | both a b => s!"APP APP ZPUSH {a.text} {b.text}"
  | imp a b => s!"APP APP ZIMP {a.text} {b.text}"
  | iff a b => s!"APP APP ZIFF {a.text} {b.text}"
  | guard a b => s!"APP APP ZGUARD {a.text} {b.text}"

def slot : ℕ → Code
  | 0 => hd
  | i+1 => dot (slot i) tl

/-- Only the operations of the callable set language are needed here.
The final kernel equality checks the entire specialization. -/
def arg {n : ℕ} : Exp n → Code
  | .var i => slot i.val
  | .post t x => dot (if t == Formal.first then hd else if t == Formal.second then tl else box) (arg x)
  | .ap x y => call (arg x) (arg y)
  | .lit _ => hd

def conj (a b : Code) : Code :=
  match a,b with
  | imp p q,imp u v => if p == v && q == u then iff p q else both a b
  | _,_ => both a b

def pack {n : ℕ} : Form n → Code
  | .eq x (.lit _) => zero (arg x)
  | .eq x y => atom (arg x) (arg y)
  | .neg (.meet p (.neg q)) => imp (pack p) (pack q)
  | .neg p => negative (pack p)
  | .meet p q => conj (pack p) (pack q)
  | .all p =>
    match pack p with
    | imp (atom (call (dot tl z) hd) (dot box hd)) q => guard z q
    | q => reject (negative q)

def sentence := negative (reject (pack body))

set_option maxRecDepth 4096 in
theorem exact : sentence.expand = model := by rfl
end Code


/-! ## Finite simulation of the change of premise

The sequent rules below use the packed spelling of the binary relation.
In particular, transitivity and pairing are the existing sparse rules.
-/

open Projection
def tags : Bundle :=
  [two fun x y => ⟨[],ok (atom x y)⟩,
   one fun x => ⟨[],seq (right x) (test x)⟩,
   one fun x => ⟨[],seq (test x) (right x)⟩,
   two fun p q => ⟨[seq p q],ok p⟩,
   two fun p q => ⟨[seq p q],ok q⟩,
   fun σ => ⟨[seq (σ 0) (σ 1),seq (σ 1) (σ 2)],seq (σ 0) (σ 2)⟩,
   two fun p q => ⟨[ok p,ok q],seq (push p q) p⟩,
   two fun p q => ⟨[ok p,ok q],seq (push p q) q⟩,
   fun σ => ⟨[seq (σ 0) (σ 1),seq (σ 0) (σ 2)],seq (σ 0) (push (σ 1) (σ 2))⟩,
   two fun p q => ⟨[seq p q],seq (neg q) (neg p)⟩,
   two fun p q => ⟨[seq p q],seq (deny q) (deny p)⟩,
   one fun p => ⟨[ok p],seq (neg p) (left p)⟩,
   one fun p => ⟨[ok p],seq (left p) (neg p)⟩,
   one fun p => ⟨[ok p],seq p (left (left p))⟩,
   one fun p => ⟨[ok p],seq (left (left p)) p⟩]

private theorem run {s : Bundle} (h : tags ⊆ s) (i : Fin 15) (p q r : Term) :
    Fires s ((tags.get i) (fun | 0 => p | 1 => q | _ => r)) := by
  intro k
  exact .fire (h (List.get_mem tags i)) _ (List.forall_iff_forall_mem.mp k)

theorem Step.replay {s : Bundle} (h : tags ⊆ s) {p q : Term} (d : Step p q) :
    Proves s (seq p q) := by
  induction d with
  | atom x y => exact run h 0 x y .k trivial
  | zero x => exact run h 1 x .k .k trivial
  | legacy x => exact run h 2 x .k .k trivial
  | @source p q _ i => exact run h 3 p q .k i
  | @target p q _ i => exact run h 4 p q .k i
  | @trans p q r _ _ i j => exact run h 5 p q r ⟨i,j⟩
  | @fst p q _ _ i j => exact run h 6 p q .k ⟨i,j⟩
  | @snd p q _ _ i j => exact run h 7 p q .k ⟨i,j⟩
  | @pair p q r _ _ i j => exact run h 8 p q r ⟨i,j⟩
  | @negative p q _ i => exact run h 9 p q .k i
  | @reject p q _ i => exact run h 10 p q .k i
  | @short p _ i => exact run h 11 p .k .k i
  | @long p _ i => exact run h 12 p .k .k i
  | @intro p _ i => exact run h 13 p .k .k i
  | @elim p _ i => exact run h 14 p .k .k i

/-! ## Cost of eliminating the transition pair

A step here is a single rule instance, equality operation or checked
conversion in the open algebra. In the packed proof presentation a single
binary sequent is stored as the proof of its pointwise pair.
-/

namespace Trace
open scoped Algebra
open TraceTest (machine)
local notation "K" => Term.k
local notation "B" => Term.b
local notation "CB" => (Term.c ▹ Term.b)
local notation "v(" t ")" => (Algebra.denote t : Audit.Open)

def source (d e : Term) := atom ((CB ▹ d) ◆ B) ((CB ▹ e) ◆ CB)
def result (d e : Term) :=
  atom ((B ▹ (machine ▹ d)) ◆ CB) ((CB ▹ (machine ▹ e)) ◆ CB)

def transport := two fun d e => ⟨[ok (source d e)],seq (source d e) (result d e)⟩
def project := two fun r rep =>
  ⟨[.eq (r ◆ rep) .identity],.eq ((rep ◆ r) ◆ (rep ◆ r)) (rep ◆ r)⟩
def applyProof := two fun p x => ⟨[proves p],proves (p ◆ x)⟩
def mp := two fun p q => ⟨[seq p q,truth p],truth q⟩
def form := two fun p q => ⟨[],ok (atom p q)⟩
def localRules : Bundle := [transport,project,applyProof,mp,form] ++ Work.Direct.equations ++ bridges

/-- Count the additional steps after a supplied equality. -/
inductive Cost (inputClaim : Claim) : Claim → ℕ → Prop where
  | hypothesis : Cost inputClaim inputClaim 0
  | refl (x : Term) : Cost inputClaim (.eq x x) 1
  | convert {x y : Term} : v(x) = v(y) → Cost inputClaim (.eq x y) 1
  | trans {x y z i j} : Cost inputClaim (.eq x y) i → Cost inputClaim (.eq y z) j →
      Cost inputClaim (.eq x z) (i+j+1)
  | ap {x y f g i j} : Cost inputClaim (.eq f g) i → Cost inputClaim (.eq x y) j →
      Cost inputClaim (.eq (f ▹ x) (g ▹ y)) (i+j+1)
  | change {x y i j} : Cost inputClaim (proves x) i → Cost inputClaim (.eq x y) j →
      Cost inputClaim (proves y) (i+j+1)
  | fact {c : Family} : c ∈ localRules → ∀ σ, (c σ).inputs = [] → Cost inputClaim (c σ).output 1
  | use {c : Family} {p i} : c ∈ localRules → ∀ σ, (c σ).inputs = [p] →
      Cost inputClaim p i → Cost inputClaim (c σ).output (i+1)
  | both {c : Family} {p q i j} : c ∈ localRules → ∀ σ, (c σ).inputs = [p,q] →
      Cost inputClaim p i → Cost inputClaim q j → Cost inputClaim (c σ).output (i+j+1)

theorem Cost.replay {g p : Claim} {n : ℕ} (d : Cost g p n) {rep : Bundle}
    (k : localRules ⊆ rep) (a : Proves rep g) : Proves rep p := by
  induction d with
  | hypothesis => exact a
  | refl => exact .refl _
  | convert h =>
    exact Work.Direct.basic (fun _ e => k (List.mem_append_left _ (List.mem_append_right _ e)))
      (Delta.red.beta h)
  | trans _ _ h i => exact .trans h i
  | ap _ _ h i => exact .ap h i
  | change _ _ h i => exact .yes h i
  | fact m σ e => exact .fire (k m) σ (by simp [e])
  | use m σ e _ h => exact .fire (k m) σ (by rw [e]; simpa using h)
  | both m σ e _ _ h i =>
    apply Proves.fire (k m) σ
    rw [e]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    exact fun _ t => t.elim (fun u => u.symm ▸ h) (fun u => u.symm ▸ i)

private def assign (x y : Term) : ℕ → Term := fun | 0 => x | _ => y

private theorem atIndex (i : Fin 5) :
    [transport,project,applyProof,mp,form].get i ∈ localRules :=
  List.mem_append_left _ (List.mem_append_left _ (List.get_mem [transport,project,applyProof,mp,form] i))

private theorem equal :
    Work.both (fun x y => truth (atom x y)) Claim.eq ⊆ localRules :=
  fun _ h => List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ h))

theorem range (r rep : Term) :
    Cost (.eq (r ◆ rep) .identity) (.eq ((rep ◆ r) ◆ (rep ◆ r)) (rep ◆ r)) 1 :=
  .use (atIndex 1) (assign r rep) rfl .hypothesis

private theorem specialize (d e r : Term) :
    v(push (source d e) (result d e) ◆ (K ▹ r)) =
      v(push (atom (K ▹ (post r ◆ d)) (K ▹ (pre r ◆ e)))
        (atom (K ▹ ((machine ▹ d) ◆ pre r)) (K ▹ (pre r ◆ (machine ▹ e))))) := by
  apply Audit.open_base.ext
  intro x
  simp only [source,result,atom,post,pre,Audit.compose,Audit.pushed,Audit.act,
    Algebra.k_apply,Algebra.c_apply]
  rfl

theorem free (d e r : Term) :
    Cost (.eq (post r ◆ d) (pre r ◆ e)) (.eq ((machine ▹ d) ◆ pre r)
      (pre r ◆ (machine ▹ e))) 16 := by
  let x := post r ◆ d
  let y := pre r ◆ e
  let a := (machine ▹ d) ◆ pre r
  let b := pre r ◆ (machine ▹ e)
  let g := Claim.eq x y
  have t : Cost g (ok (source d e)) 1 :=
    .fact (atIndex 4) (assign ((CB ▹ d) ◆ B) ((CB ▹ e) ◆ CB)) rfl
  have u : Cost g (seq (source d e) (result d e)) 2 :=
    .use (atIndex 0) (assign d e) rfl t
  have w := Cost.use (atIndex 2) (assign (push (source d e) (result d e)) (K ▹ r)) rfl u
  have q := Cost.change w (.convert (specialize d e r))
  have i : Cost g (truth (atom (K ▹ x) (K ▹ y))) 3 :=
    .use (equal (.tail _ (.head _))) (assign (K ▹ x) (K ▹ y)) rfl (.ap (.refl K) .hypothesis)
  have j := Cost.both (atIndex 3) (assign (atom (K ▹ x) (K ▹ y)) (atom (K ▹ a) (K ▹ b))) rfl q i
  have k : Cost g (.eq (K ▹ a) (K ▹ b)) 10 := Cost.use (equal (.head _)) (assign (K ▹ a) (K ▹ b)) rfl j
  refine Cost.trans (x := a) (y := K ▹ a ▹ K) (.convert ?_)
    (.trans (.ap k (.refl K)) (.convert ?_)) <;> simp only [Audit.act,Algebra.k_apply,b]

theorem packed_steps {d e r : Term} (p : Eqn (post r ◆ d) (pre r ◆ e)) :
    (packedStep p).steps.length = p.steps.length + 31 := by
  simp only [packedStep,Deduction.comp,Deduction.arg,Projection.left,Projection.right,
    compute,Deduction.steps,List.length_append,List.length_cons,List.length_nil]
  omega

end Trace

def additions : Bundle :=
  [assume (truth Code.sentence.expand)] ++ tags ++
    Unified.exchange.map Schema.Clause.family ++ (bridges ++ [sameState,changeOutput])

theorem recover {s : Bundle} (h : additions ⊆ s) : Proves s (FirstOrder.claim base) := by
  have k : tags ⊆ s := fun _ m => h (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ m)))
  have v : Proves s (truth model) := by
    rw [← Code.exact]
    exact .fire (h (.head _)) (fun _ => .k) (fun _ j => nomatch j)
  have z : Proves s (seq top model) := by
    have x : Unified.exchange.map Schema.Clause.family ⊆ s :=
      fun _ m => h (List.mem_append_left _ (List.mem_append_right _ m))
    apply Proves.fire (x (.tail _ (.head _))) (fun _ => model)
    exact fun _ m => (List.mem_singleton.mp m).symm ▸ v
  exact run k 5 top model base.term ⟨z,model_conversion.1.replay k⟩

/-! ## Signed simulation on the smaller foundation

The redundant hypothesis of the old pull rule is itself a theorem.
A reverse inference against it is excluded by soundness of the source.
-/

open Signed Flat
abbrev rowOf (c : UnaryHorn.Clause Unit) := raw (Mixed.plain c)
def shortcuts : Bundle := [rowOf Single.start,rowOf Leibniz.substitute,
  Trace.transport,Trace.project,Trace.mp]
def ConcreteHOL := Cover.theory false false ++ (additions ++ shortcuts)

private abbrev small := Work.Direct.small false
private abbrev stage := Work.Direct.theory false small ++ (additions ++ shortcuts)
private theorem inc : Work.Direct.fragment false small ⊆ stage :=
  fun _ m => List.mem_append_left _ (Work.Direct.included _ _ m)

private theorem extra : additions ⊆ stage :=
  fun _ m => List.mem_append_right _ (List.mem_append_left _ m)

private theorem logical : tags ⊆ stage :=
  fun _ m => extra (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ m)))

private theorem atRow (i : Fin 12) :
    let c := (Work.Direct.list false).get i
    Work.Direct.row (small c) c ∈ stage :=
  inc (List.mem_append_right _ (List.mem_map_of_mem (List.get_mem (Work.Direct.list false) i)))

private def Run (r : Rule) :=
  ∀ ⦃l a⦄, Direction r l a → a.True → (∀ x ∈ l, Proves stage x) → Proves stage a

private theorem useRow {c : Family} (m : c ∈ stage) (σ : ℕ → Term) : Run (c σ) :=
  fun _ _ d _ => native (List.Subset.refl stage) c m σ d

private theorem adapt {c : Family} (m : c ∈ stage) (σ : ℕ → Term)
    {p q : Claim} (x y : Term) (e : (c σ).inputs = [q])
    (o : (c σ).output = proves y)
    (i : Proves stage p → Proves stage q)
    (j : ∀ {r}, Opposite p r → ∃ t, Opposite q t ∧ (Proves stage t → Proves stage r))
    (k : Proves stage (.eq y x)) : Run ⟨[p],proves x⟩ := by
  intro l a d _ h
  cases d with
  | forward =>
    have g := i (h _ (.head _))
    have b : Proves stage (c σ).output :=
      .fire m σ (by rw [e]; exact fun _ r => (List.mem_singleton.mp r).symm ▸ g)
    exact .yes (o ▸ b : Proves stage (proves y)) k
  | reverse f g u =>
    obtain rfl := List.mem_singleton.mp u
    obtain ⟨t,v,z⟩ := j f
    apply z
    cases g
    exact .contra m σ v (by rw [o]; exact Opposite.yes) (by rw [e]; exact .head _)
      (.no (h _ (.head _)) (.symm k)) (by rw [e]; exact fun _ r n => (n (List.mem_singleton.mp r)).elim)

private theorem formReverse {r : Claim} {p : Term} (i : Opposite (ok p) r) :
    ∃ t, Opposite (formed p) t ∧ (Proves stage t → Proves stage r) := by
  have k : unary formed ok ⊆ stage :=
    fun _ m => Work.Direct.superset inc (List.mem_append_right _ m)
  exact ⟨_,.yes,fun h => .contra (k (.tail _ (.head _))) (fun _ => p) i .yes (.head _) h
    (fun _ r n => (n (List.mem_singleton.mp r)).elim)⟩

private theorem named (t : Expr ℕ) (σ : ℕ → Term) :
    Proves stage (.eq (Alias.key (fun _ => some false) t σ) (t.eval σ)) :=
  Work.Direct.basic (Work.Direct.back inc) (Alias.same ..)

private theorem pullRun (σ : ℕ → Term) : Run (rowOf Single.pull σ) := by
  let z := σ 0
  let w := σ 1
  let t := Single.key.eval σ
  change Run ⟨[proves z,proves (t ◆ w)],proves (z ◆ (w ▹ Single.seed))⟩
  intro l a d u h
  cases d with
  | forward => exact Work.Direct.act inc _ _ (h _ (.head _))
  | reverse i j m =>
    rcases List.mem_cons.mp m with rfl|m
    · exact .contra (Work.Direct.superset inc (List.mem_append_left _ (.head _)))
        (fun n => if n = 0 then z else w ▹ Single.seed) i j (.head _) (h _ (.head _))
        (fun _ e n => (n (List.mem_singleton.mp e)).elim)
    obtain rfl := List.mem_singleton.mp m
    have c : rowOf Single.start ∈ core true := by
      rw [Alias.unpack]
      exact List.mem_append_right _ (.tail _ (.tail _ (.tail _ (.head _))))
    exact ((i.iff.mp u) (Work.pull t w (core_certified true _ c σ trivial))).elim

private theorem oldRows (c : Family) (m : c ∈ (Alias.list true).map raw) (σ : ℕ → Term) :
    Run (c σ) := by
  have r : shortcuts ⊆ stage :=
    fun _ j => List.mem_append_right _ (List.mem_append_right _ j)
  have tag (i : Fin 15) := useRow (logical (List.get_mem tags i))
  have s := Work.Direct.self inc
  change c ∈ [rowOf (FoldPair.chain true),rowOf (FoldPair.both true),rowOf Leibniz.substitute,
    rowOf Single.start,rowOf Single.pull,rowOf (Rejection.rule .left),rowOf (Rejection.rule .right),
    rowOf (Rejection.rule .intro),rowOf (Rejection.rule .elim),rowOf Pairs.fixed,
    rowOf Flat.Annihilator.collectRule,rowOf Double.separation] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tag 5 (fun | 0 => Formal.first ◆ σ 0 | 1 => Formal.second ◆ σ 0 | _ => σ 1)
  · exact tag 8 (fun | 0 => Formal.first ◆ σ 0 | 1 => Formal.second ◆ σ 0 | _ => σ 1)
  · exact useRow (r (.tail _ (.head _))) σ
  · exact useRow (r (.head _)) σ
  · exact pullRun σ
  · exact tag 6 σ
  · exact tag 7 σ
  · exact useRow (atRow 4) σ
  · exact adapt (atRow 5) σ (p := ok (σ 0)) _ _ rfl rfl (s _).mpr formReverse (.refl _)
  · have e := named Alias.invariantBody σ
    apply adapt (atRow 9) σ _ _ rfl rfl (fun h => .yes h (.symm e)) _ (named Pairs.fixed.output σ)
    intro a h
    cases h
    exact ⟨_,.yes,fun g => .no g e⟩
  · exact adapt (atRow 10) σ (p := ok (σ 0)) _ _ rfl rfl (s _).mpr formReverse
      (named Flat.Annihilator.collectRule.output σ)
  · exact useRow (atRow 11) σ

private theorem localIn : Trace.localRules ⊆ stage := by
  have j : shortcuts ⊆ stage :=
    fun _ m => List.mem_append_right _ (List.mem_append_right _ m)
  intro c m
  rcases List.mem_append.mp m with m|m
  · rcases List.mem_append.mp m with m|m
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl|rfl
      · exact j (.tail _ (.tail _ (.head _)))
      · exact j (.tail _ (.tail _ (.tail _ (.head _))))
      · exact Work.Direct.superset inc (List.mem_append_left _ (.head _))
      · exact j (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
      exact logical (.head _)
    exact Work.Direct.back inc m
  exact extra (List.mem_append_right _ (List.mem_append_left _ m))

private theorem stageRun (c : Family) (m : c ∈ bundle) (σ : ℕ → Term) :
    Run (c σ) := by
  rcases List.mem_append.mp m with m|m
  · rcases List.mem_append.mp m with m|m
    · rcases List.mem_append.mp m with m|m
      · rw [Alias.unpack] at m
        rcases List.mem_append.mp m with m|m
        · exact useRow (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ m))) σ
        exact oldRows c m σ
      obtain rfl := List.mem_singleton.mp m
      have v : Proves stage (FirstOrder.Key.query base) :=
        .yes (recover extra) (.ap (.refl _) (.symm (Work.Direct.basic (Work.Direct.back inc)
          (FirstOrder.Key.conversion base))))
      exact fun _ _ d _ => assume_iff.mpr v _ (.head _) σ d
    rcases List.mem_append.mp m with m|m
    · exact useRow (extra (List.mem_append_right _ (List.mem_append_left _ m))) σ
    rcases List.mem_cons.mp m with rfl|m
    · intro l a d _ h
      cases d with
      | forward =>
        exact (Trace.free (Formal.first ▹ σ 0) (Formal.second ▹ σ 0) (σ 1)).replay localIn
          (h _ (.head _))
      | reverse _ j _ => cases j
    exact useRow (extra (List.mem_append_right _ (List.mem_append_right _ m))) σ
  exact useRow (extra (List.mem_append_left _ (List.mem_append_right _ m))) σ

private theorem replayStage {a : Claim} (d : Proves bundle a) : Proves stage a := by
  have ok := HOL.certified
  induction d with
  | refl => exact .refl _
  | symm _ h => exact .symm h
  | trans _ _ h k => exact .trans h k
  | ap _ _ h k => exact .ap h k
  | yes _ _ h k => exact .yes h k
  | no _ _ h k => exact .no h k
  | le _ _ _ h k j => exact .le h k j
  | nle _ _ _ h k j => exact .nle h k j
  | fire m σ g h => exact stageRun _ m σ .forward ((Proves.fire m σ g).sound ok) h
  | contra m σ j k u f g n h =>
    apply stageRun _ m σ (.reverse j k u) ((Proves.contra m σ j k u f g).sound ok)
    intro x e
    rcases List.mem_cons.mp e with rfl|e
    · exact n
    obtain ⟨v,b⟩ := List.mem_filter.mp e
    exact h _ v (bne_iff_ne.mp b)

/-- The only changed sentence is recovered inside the target theory, so the
translation on the original vocabulary is the identity, including signs. -/
theorem simulation {a : Claim} (d : Proves bundle a) : Proves ConcreteHOL a :=
  (Cover.exact false false _ _).mp (replayStage d)
open FirstOrder Sequent
open Hstar.Membership

theorem transfer {q : Form 0}
    (h : ∀ {A : Type} [Nonempty A] (o : Ops A), base.true o → q.true o) :
    Proves ConcreteHOL (truth (Key.term q)) := by
  apply Signed.lift (t := ConcreteHOL) (s := Cover.theory false false ++ additions)
  · intro c m
    exact (List.mem_append.mp m).elim (List.mem_append_left _)
      (fun j => List.mem_append_right _ (List.mem_append_left _ j))
  apply (Cover.exact false false additions _).mp
  let u := Work.Direct.theory false (Work.Direct.small false) ++ additions
  have i : Work.Direct.fragment false (Work.Direct.small false) ⊆ u :=
    fun _ m => List.mem_append_left _ (Work.Direct.included _ _ m)
  have j : additions ⊆ u := fun _ m => List.mem_append_right _ m
  have d := (Flat.Annihilator.read (Work.Direct.original i) Delta.red.computes).logic
  have read (p : Form 0) :
      Proves u (claim p) ↔ FirstOrder.relation u (trivialQ Delta.Plain)
        (p.read FirstOrder.lit (FirstOrder.lit ∘ Fin.elim0)) := by
    erw [claim,seq,← Work.Direct.key i,FirstOrder.relation,Flat.entail,Form.erase_read,
      trivialQ,Flat.erase_eq (U := Delta.Program)]
    rfl
  have e : Proves u (claim q) := by
    apply (read q).mpr
    apply d.trans ((read base).mp (recover j))
    have := FirstOrder.countable
    apply FirstOrder.consequence FirstOrder.lit d
    intro w x
    let _ : Nonempty w.Domain := ⟨w.name (.const (FirstOrder.lit .k))⟩
    rw [show x = Fin.elim0 by funext a; exact a.elim0]
    exact h _
  have eq := Work.Direct.basic (Work.Direct.back i) (Key.conversion q)
  have packed : Proves u (Key.query q) := .yes e (.ap (.refl _) (.symm eq))
  have x : Unified.exchange.map Schema.Clause.family ⊆ u :=
    fun _ m => j (List.mem_append_left _ (List.mem_append_right _ m))
  apply Proves.fire (x (.head _)) (fun _ => Key.term q)
  exact fun _ m => (List.mem_singleton.mp m).symm ▸ packed

theorem zfc {p : Hstar.Membership.Sentence} (d : ZFC.Derivation p) :
    Proves ConcreteHOL (truth (Key.term (Applying.conclusion p))) :=
  transfer fun o a => (Applying.conclusion_iff o p).mpr ⟨a,fun _ w => d.valid _ w.universeOf.zfc⟩

theorem hol {n : ℕ} {Γ : Context n} {H : List (Tm n)} {p : Tm n} (d : Derives Γ H p) :
    Proves ConcreteHOL (truth (HOL.target Γ H p)) :=
  transfer fun o a => (Applying.conclusion_iff o _).mpr ⟨a,fun _ w => d.closed (HOL.model w)⟩



end Hstar.Observation.Completion.HOL.Presentation
