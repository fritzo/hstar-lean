module

public import Hstar.Oracle.PredicateAlgebra
import Hstar.Oracle.HyperarithmeticalSupport
import Hstar.Oracle.CompletedOrder

/-! # Finite abstract Horn calculus for the residual hyperdoctrine

Defines a finite, decidably checkable syntactic Horn calculus (`HType`, `HMor`,
`HPred`, `HProof`) where every inference rule has at most 3 free variables,
tracks computable proof width (distinct intermediate predicate E-classes) and
step count, proves soundness (`HProof.sound`) in `Hstar.Observation.Completion`,
and separates recursively enumerable syntactic derivability from semantic truth
in `Completion` (`semantic_truth_not_re`).
-/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion.HornCalc

open Hstar.Observation.Completion
open Hstar.ClosedLambda Hstar.TestingLogic Hstar.TestingLogic.Testable
open Hstar.PartrecCompiler (num)

local notation "ap" => Behavior.app
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "INR" => embed (Algebra.denote Term.inr)
local notation "S" => embed (Algebra.denote Term.s)

/-! ## Finite syntactic language of types, morphisms, and predicates -/

/-- Simple product types generated from `Nat`. -/
inductive HType where
  | nat
  | prod (A B : HType)
  deriving DecidableEq, Repr

/-- Semantic carrier type of an `HType`. -/
abbrev HType.Carrier : HType → Type
  | .nat => ℕ
  | .prod A B => A.Carrier × B.Carrier

/-- Canonical `DiscreteTestable` structure of an `HType`. -/
def HType.testable : (A : HType) → DiscreteTestable A.Carrier
  | .nat => DiscreteTestable.nat
  | .prod A B => DiscreteTestable.prod A.testable B.testable

/-- Syntactic total morphisms between `HType`s. -/
inductive HMor : HType → HType → Type where
  | id (A : HType) : HMor A A
  | comp {A B C : HType} (g : HMor B C) (f : HMor A B) : HMor A C
  | fst (A B : HType) : HMor (.prod A B) A
  | snd (A B : HType) : HMor (.prod A B) B
  | prodL {A' A B : HType} (f : HMor A' A) : HMor (.prod A' B) (.prod A B)
  | prodR {A B' B : HType} (g : HMor B' B) : HMor (.prod A B') (.prod A B)
  | constNat (A : HType) (k : ℕ) : HMor A .nat
  | succ : HMor .nat .nat

/-- Unindexed structural key for `HMor`, with kernel-reducible `DecidableEq`. -/
inductive MorKey where
  | id (A : HType)
  | comp (g f : MorKey)
  | fst (A B : HType)
  | snd (A B : HType)
  | prodL (f : MorKey)
  | prodR (g : MorKey)
  | constNat (A : HType) (k : ℕ)
  | succ
  deriving DecidableEq, Repr

/-- Canonical structural key for `HMor`. -/
def HMor.key : {A B : HType} → HMor A B → MorKey
  | _, _, .id A => .id A
  | _, _, .comp g f => .comp g.key f.key
  | _, _, .fst A B => .fst A B
  | _, _, .snd A B => .snd A B
  | _, _, .prodL f => .prodL f.key
  | _, _, .prodR g => .prodR g.key
  | _, _, .constNat A k => .constNat A k
  | _, _, .succ => .succ

/-- Semantic function on carriers denoted by an `HMor`. -/
def HMor.fn : {A B : HType} → HMor A B → A.Carrier → B.Carrier
  | _, _, .id _ => _root_.id
  | _, _, .comp g f => g.fn ∘ f.fn
  | _, _, .fst _ _ => Prod.fst
  | _, _, .snd _ _ => Prod.snd
  | _, _, .prodL f => fun p => (f.fn p.1, p.2)
  | _, _, .prodR g => fun p => (p.1, g.fn p.2)
  | _, _, .constNat _ k => fun _ => k
  | _, _, .succ => Nat.succ

/-- Semantic `Completion` combinator realizing an `HMor`. -/
def HMor.sem : {A B : HType} → HMor A B → Completion
  | _, _, .id _ => I
  | _, _, .comp g f => Completion.comp g.sem f.sem
  | _, _, .fst _ _ => embed fstProj
  | _, _, .snd _ _ => embed sndProj
  | _, _, .prodL f => prodMapL f.sem
  | _, _, .prodR g => prodMapR g.sem
  | _, _, .constNat _ k => app K (embed (num k))
  | _, _, .succ => INR

theorem HMor.sem_encode {A B : HType} (m : HMor A B) (a : A.Carrier) :
    app m.sem (embed (A.testable.encode a)) = embed (B.testable.encode (m.fn a)) := by
  induction m with
  | id _ => exact identity_apply _
  | comp g f ihg ihf => rw [HMor.sem, HMor.fn, Function.comp_apply, comp_apply, ihf a, ihg (f.fn a)]
  | fst A B => exact fstProj_encode A.testable.toTestable B.testable.toTestable a
  | snd A B => exact sndProj_encode A.testable.toTestable B.testable.toTestable a
  | prodL f ih =>
    exact prodMapL_encode (T₁' := _) (T₁ := _) (T₂ := _) ih a
  | prodR g ih =>
    exact prodMapR_encode (T₁ := _) (T₂' := _) (T₂ := _) ih a
  | constNat A k =>
    rw [HMor.sem, HMor.fn, k_apply]
    change embed (num k) = embed (numeral k)
    rw [Reach.numeral_eq]
  | succ =>
    rw [HMor.sem, HMor.fn]
    change app INR (embed (numeral a)) = embed (numeral (a + 1))
    rw [Reach.numeral_eq, Reach.numeral_eq, app_embed]; rfl

/-- Syntactic predicate expressions over indexed atomic predicates `atom sym A`
and indexed binary relations `r : ℕ`. -/
inductive HPred : HType → Type where
  | atom (sym : ℕ) (A : HType) : HPred A
  | bot (A : HType) : HPred A
  | top (A : HType) : HPred A
  | zero : HPred .nat
  | and {A : HType} (p q : HPred A) : HPred A
  | or {A : HType} (p q : HPred A) : HPred A
  | impl {A : HType} (p q : HPred A) : HPred A
  | pull {A B : HType} (m : HMor A B) (p : HPred B) : HPred A
  | existsFst {A B : HType} (p : HPred (.prod A B)) : HPred A
  | forallFst {A B : HType} (p : HPred (.prod A B)) : HPred A
  | diamondRel (r : ℕ) {A : HType} (d p : HPred A) : HPred A
  | boxRel (r : ℕ) {A : HType} (d q : HPred A) : HPred A
  | ig (r : ℕ) {A : HType} (d : HPred A) : HPred A

/-- Unindexed structural key for `HPred`, with kernel-reducible `DecidableEq`
for exact computable proof-width counting. -/
inductive PredKey where
  | atom (sym : ℕ) (A : HType)
  | bot (A : HType)
  | top (A : HType)
  | zero
  | and (p q : PredKey)
  | or (p q : PredKey)
  | impl (p q : PredKey)
  | pull (m : MorKey) (p : PredKey)
  | existsFst (p : PredKey)
  | forallFst (p : PredKey)
  | diamondRel (r : ℕ) (d p : PredKey)
  | boxRel (r : ℕ) (d q : PredKey)
  | ig (r : ℕ) (d : PredKey)
  deriving DecidableEq, Repr

/-- Canonical structural key for `HPred`. -/
def HPred.key : {A : HType} → HPred A → PredKey
  | _, .atom sym A => .atom sym A
  | _, .bot A => .bot A
  | _, .top A => .top A
  | _, .zero => .zero
  | _, .and p q => .and p.key q.key
  | _, .or p q => .or p.key q.key
  | _, .impl p q => .impl p.key q.key
  | _, .pull m p => .pull m.key p.key
  | _, .existsFst p => .existsFst p.key
  | _, .forallFst p => .forallFst p.key
  | _, .diamondRel r d p => .diamondRel r d.key p.key
  | _, .boxRel r d q => .boxRel r d.key q.key
  | _, .ig r d => .ig r d.key

/-- Semantic environment assigning each atomic predicate symbol to a `Classifies` predicate
and each relation symbol to a `RepresentsTrans` transition. -/
structure SemEnv where
  prop : (sym : ℕ) → (A : HType) → A.Carrier → Prop
  cls : (sym : ℕ) → (A : HType) → Completion
  valid : ∀ sym A, Classifies A.testable.toTestable (prop sym A) (cls sym A)
  relProp : (r : ℕ) → (A : HType) → A.Carrier → A.Carrier → Prop
  relTrans : (r : ℕ) → (A : HType) → Completion
  relValid : ∀ r A, RepresentsTrans A.testable.toTestable (relProp r A) (relTrans r A)

/-- Logical proposition denoted by a syntactic predicate expression. -/
def HPred.prop (env : SemEnv) : {A : HType} → HPred A → A.Carrier → Prop
  | _, .atom name A => env.prop name A
  | _, .bot _ => fun _ => False
  | _, .top _ => fun _ => True
  | _, .zero => fun n => n = 0
  | _, .and p q => fun x => p.prop env x ∧ q.prop env x
  | _, .or p q => fun x => p.prop env x ∨ q.prop env x
  | _, .impl p q => fun x => p.prop env x → q.prop env x
  | _, .pull m p => fun x => p.prop env (m.fn x)
  | _, .existsFst p => fun a => ∃ b, p.prop env (a, b)
  | _, .forallFst p => fun a => ∀ b, p.prop env (a, b)
  | _, .diamondRel (A := A) r d p =>
      fun y => d.prop env y ∧ ∃ x, p.prop env x ∧ env.relProp r A y x
  | _, .boxRel (A := A) r d q =>
      fun x => ∀ y, d.prop env y → env.relProp r A y x → q.prop env y
  | _, .ig (A := A) r d => AccIn (d.prop env) (env.relProp r A)

/-- Completed classification in `Completion` denoted by a syntactic predicate expression. -/
def HPred.sem (env : SemEnv) : {A : HType} → HPred A → Completion
  | _, .atom name A => env.cls name A
  | _, .bot A => botClass A.testable
  | _, .top A => topClass A.testable.toTestable
  | _, .zero => zeroClass
  | _, .and p q => app (app S (p.sem env)) (q.sem env)
  | _, .or p q => p.sem env ⊔ q.sem env
  | _, .impl (A := A) p q => implClass A.testable (p.sem env) (q.sem env)
  | _, .pull (A := A) m p => pullbackClass A.testable.toTestable m.sem (p.sem env)
  | _, .existsFst (A := A) (B := B) p => Completion.existsFst A.testable B.testable.toTestable (p.sem env)
  | _, .forallFst (A := A) (B := B) p => Completion.forallFst A.testable B.testable (p.sem env)
  | _, .diamondRel (A := A) r d p =>
      diamondOp A.testable.toTestable A.testable
        (Completion.comp (boxMask A.testable.cast (d.sem env)) (bindC (env.relTrans r A)))
        (p.sem env)
  | _, .boxRel (A := A) r d q =>
      Completion.boxRel A.testable (d.sem env) (env.relTrans r A) (q.sem env)
  | _, .ig (A := A) r d =>
      igClass A.testable (d.sem env) (env.relTrans r A)

theorem HPred.classifies (env : SemEnv) :
    {A : HType} → (p : HPred A) → Classifies A.testable.toTestable (p.prop env) (p.sem env)
  | _, .atom name A => env.valid name A
  | _, .bot A => classifies_botClass A.testable
  | _, .top A => classifies_topClass A.testable.toTestable
  | _, .zero => classifies_zeroClass
  | _, .and p q => (p.classifies env).and (q.classifies env)
  | _, .or p q => (p.classifies env).sup (q.classifies env)
  | _, .impl p q => classifies_implClass (p.classifies env) (q.classifies env)
  | _, .pull (A := A) (B := B) m p =>
      classifies_pullback (T₁ := A.testable.toTestable) (T₂ := B.testable.toTestable)
        (p.classifies env) m.sem_encode
  | _, .existsFst p => classifies_existsFst (p.classifies env)
  | _, .forallFst p => classifies_forallFst (p.classifies env)
  | _, .diamondRel (A := A) r d p =>
      classifies_diamondOp_masked (p.classifies env) (d.classifies env) (env.relValid r A).to₂
  | _, .boxRel (A := A) r d q =>
      classifies_boxRel (d.classifies env) (q.classifies env) (env.relValid r A)
  | _, .ig (A := A) r d =>
      classifies_igClass (d.classifies env) (env.relValid r A)

/-! ## Finite <= 3-variable Horn proof trees and computable width metrics -/

/-- A Horn theory is a finite list of ground inequalities `(A, p, q)`. -/
abbrev Theory := List (Σ A : HType, HPred A × HPred A)

/-- Finite syntactic derivations in the <= 3-variable residual hyperdoctrine Horn calculus.
Every constructor uses at most 3 free predicate/morphism variables. -/
inductive HProof (Γ : Theory) : {A : HType} → HPred A → HPred A → Type where
  /-- Ground theory axiom (0 vars). -/
  | ax {A : HType} {p q : HPred A} (h : ⟨A, (p, q)⟩ ∈ Γ) : HProof Γ p q
  /-- Reflexivity (1 var). -/
  | refl {A : HType} (p : HPred A) : HProof Γ p p
  /-- Transitivity (3 vars). -/
  | trans {A : HType} {p q r : HPred A} : HProof Γ p q → HProof Γ q r → HProof Γ p r
  /-- Top introduction (1 var). -/
  | topIntro {A : HType} (p : HPred A) : HProof Γ p (.top A)
  /-- Bottom elimination (1 var). -/
  | botElim {A : HType} (p : HPred A) : HProof Γ (.bot A) p
  /-- Conjunction introduction (3 vars). -/
  | andIntro {A : HType} {r p q : HPred A} : HProof Γ r p → HProof Γ r q → HProof Γ r (.and p q)
  /-- Conjunction left elimination (2 vars). -/
  | andElimL {A : HType} (p q : HPred A) : HProof Γ (.and p q) p
  /-- Conjunction right elimination (2 vars). -/
  | andElimR {A : HType} (p q : HPred A) : HProof Γ (.and p q) q
  /-- Disjunction left introduction (2 vars). -/
  | orIntroL {A : HType} (p q : HPred A) : HProof Γ p (.or p q)
  /-- Disjunction right introduction (2 vars). -/
  | orIntroR {A : HType} (p q : HPred A) : HProof Γ q (.or p q)
  /-- Disjunction elimination (3 vars). -/
  | orElim {A : HType} {p q r : HPred A} : HProof Γ p r → HProof Γ q r → HProof Γ (.or p q) r
  /-- Heyting implication introduction (`S ⊣ Impl`, 3 vars). -/
  | implIntro {A : HType} {r p q : HPred A} : HProof Γ (.and r p) q → HProof Γ r (.impl p q)
  /-- Heyting implication elimination (`S ⊣ Impl`, 3 vars). -/
  | implElim {A : HType} {r p q : HPred A} : HProof Γ r (.impl p q) → HProof Γ (.and r p) q
  /-- Pullback monotonicity (3 vars). -/
  | pullMono {A B : HType} (m : HMor A B) {p q : HPred B} :
      HProof Γ p q → HProof Γ (.pull m p) (.pull m q)
  /-- Pullback composition left-to-right (3 vars). -/
  | pullCompL {A B C : HType} (m₁ : HMor A B) (m₂ : HMor B C) (p : HPred C) :
      HProof Γ (.pull m₁ (.pull m₂ p)) (.pull (.comp m₂ m₁) p)
  /-- Pullback composition right-to-left (3 vars). -/
  | pullCompR {A B C : HType} (m₁ : HMor A B) (m₂ : HMor B C) (p : HPred C) :
      HProof Γ (.pull (.comp m₂ m₁) p) (.pull m₁ (.pull m₂ p))
  /-- Pullback along equal total morphisms (3 vars; checked directly on `HMor.fn`). -/
  | pullMorEq {A B : HType} {m₁ m₂ : HMor A B} (h : m₁.fn = m₂.fn) (p : HPred B) :
      HProof Γ (.pull m₁ p) (.pull m₂ p)
  /-- Pullback preserves `top` (1 var). -/
  | pullTopR {A B : HType} (m : HMor A B) : HProof Γ (.top A) (.pull m (.top B))
  /-- Pullback preserves `impl` (3 vars). -/
  | pullImplL {A B : HType} (m : HMor A B) (p q : HPred B) :
      HProof Γ (.impl (.pull m p) (.pull m q)) (.pull m (.impl p q))
  /-- Existential introduction (`∃_{π₁} ⊣ π₁*`, 2 vars). -/
  | existsIntro {A B : HType} {p : HPred (.prod A B)} {q : HPred A} :
      HProof Γ p (.pull (.fst A B) q) → HProof Γ (.existsFst p) q
  /-- Existential elimination (`∃_{π₁} ⊣ π₁*`, 2 vars). -/
  | existsElim {A B : HType} {p : HPred (.prod A B)} {q : HPred A} :
      HProof Γ (.existsFst p) q → HProof Γ p (.pull (.fst A B) q)
  /-- Universal introduction (`π₁* ⊣ ∀_{π₁}`, 2 vars). -/
  | forallIntro {A B : HType} {q : HPred A} {p : HPred (.prod A B)} :
      HProof Γ (.pull (.fst A B) q) p → HProof Γ q (.forallFst p)
  /-- Universal elimination (`π₁* ⊣ ∀_{π₁}`, 2 vars). -/
  | forallElim {A B : HType} {q : HPred A} {p : HPred (.prod A B)} :
      HProof Γ q (.forallFst p) → HProof Γ (.pull (.fst A B) q) p
  /-- Beck-Chevalley for `∀_{π₁}` (2 vars). -/
  | beckChevalleyForall {A' A B : HType} (m : HMor A' A) (p : HPred (.prod A B)) :
      HProof Γ (.forallFst (.pull (.prodL m) p)) (.pull m (.forallFst p))
  /-- Classical double-negation elimination (1 var, backed by `negClass_negClass`). -/
  | dne {A : HType} (p : HPred A) :
      HProof Γ (.impl (.impl p (.bot A)) (.bot A)) p
  /-- Residual modality adjunction `diamondRel ⊣ boxRel` intro (3 vars). -/
  | diamondBoxIntro (r : ℕ) {A : HType} {d p q : HPred A} :
      HProof Γ (.diamondRel r d p) q → HProof Γ p (.boxRel r d q)
  /-- Residual modality adjunction `diamondRel ⊣ boxRel` elim (3 vars). -/
  | diamondBoxElim (r : ℕ) {A : HType} {d p q : HPred A} :
      HProof Γ p (.boxRel r d q) → HProof Γ (.diamondRel r d p) q
  /-- Relativized inductive generation closure (1 var, backed by `igClass_box_closed`). -/
  | igClosed (r : ℕ) {A : HType} (d : HPred A) :
      HProof Γ (.and d (.boxRel r d (.ig r d))) (.ig r d)
  /-- Relativized inductive generation induction (2 vars, backed by `igClass_box_induct`). -/
  | igInduct (r : ℕ) {A : HType} {d q : HPred A} :
      HProof Γ (.and d (.boxRel r d q)) q → HProof Γ (.ig r d) q
  /-- Algebraic Peano induction on `Nat` (1 var, backed by `igClass_box_induct`). -/
  | natInduct {q : HPred .nat} :
      HProof Γ .zero q → HProof Γ q (.pull .succ q) → HProof Γ (.top .nat) q
  /-- Algebraic second-coordinate induction on `Nat × Nat` (1 var, backed by `igClass_box_induct`). -/
  | natProdSndInduct {q : HPred (.prod .nat .nat)} :
      HProof Γ (.pull (.snd .nat .nat) .zero) q →
      HProof Γ q (.pull (.prodR .succ) q) →
      HProof Γ (.top (.prod .nat .nat)) q

/-! ## Computable proof-width and step-count metrics -/

/-- Total number of rule applications in a derivation tree. -/
def HProof.steps {Γ : Theory} {A : HType} {p q : HPred A} : HProof Γ p q → ℕ
  | .ax _ | .refl _ | .topIntro _ | .botElim _ | .andElimL _ _ | .andElimR _ _
  | .orIntroL _ _ | .orIntroR _ _ | .pullCompL _ _ _ | .pullCompR _ _ _
  | .pullMorEq _ _ | .pullTopR _ | .pullImplL _ _ _ | .beckChevalleyForall _ _
  | .dne _ | .igClosed _ _ => 1
  | .implIntro d | .implElim d | .pullMono _ d | .existsIntro d | .existsElim d
  | .forallIntro d | .forallElim d | .diamondBoxIntro _ d | .diamondBoxElim _ d
  | .igInduct _ d => 1 + d.steps
  | .trans d₁ d₂ | .andIntro d₁ d₂ | .orElim d₁ d₂ | .natInduct d₁ d₂
  | .natProdSndInduct d₁ d₂ => 1 + d₁.steps + d₂.steps

/-- Insert a predicate key into a deduplicated list of predicate keys. -/
def insertKey (k : PredKey) : List PredKey → List PredKey
  | [] => [k]
  | x :: xs => if k = x then x :: xs else x :: insertKey k xs

/-- Merge two deduplicated lists of predicate keys. -/
def mergeKeys : List PredKey → List PredKey → List PredKey
  | [], ys => ys
  | x :: xs, ys => insertKey x (mergeKeys xs ys)

/-- Deduplicated list of distinct syntactic predicate keys occurring in a derivation. -/
def HProof.nodeKeys {Γ : Theory} {A : HType} {p q : HPred A} : HProof Γ p q → List PredKey
  | .ax _ | .refl _ | .topIntro _ | .botElim _ | .andElimL _ _ | .andElimR _ _
  | .orIntroL _ _ | .orIntroR _ _ | .pullCompL _ _ _ | .pullCompR _ _ _
  | .pullMorEq _ _ | .pullTopR _ | .pullImplL _ _ _ | .beckChevalleyForall _ _
  | .dne _ | .igClosed _ _ =>
    insertKey p.key [q.key]
  | .implIntro d | .implElim d | .pullMono _ d | .existsIntro d | .existsElim d
  | .forallIntro d | .forallElim d | .diamondBoxIntro _ d | .diamondBoxElim _ d
  | .igInduct _ d =>
    insertKey p.key (insertKey q.key d.nodeKeys)
  | .trans d₁ d₂ | .andIntro d₁ d₂ | .orElim d₁ d₂ | .natInduct d₁ d₂
  | .natProdSndInduct d₁ d₂ =>
    insertKey p.key (insertKey q.key (mergeKeys d₁.nodeKeys d₂.nodeKeys))

/-- Proof width: number of distinct predicate E-classes required by a derivation. -/
def HProof.width {Γ : Theory} {A : HType} {p q : HPred A} (d : HProof Γ p q) : ℕ :=
  d.nodeKeys.length

/-! ## Soundness in `Hstar.Observation.Completion` -/

/-- A semantic environment models a Horn theory `Γ` if every ground axiom holds in `Completion`. -/
def Models (env : SemEnv) (Γ : Theory) : Prop :=
  ∀ e ∈ Γ, e.2.1.sem env ≤ e.2.2.sem env

/-- **Soundness of the finite Horn calculus:** every syntactic derivation
`HProof Γ p q` implies the semantic inequality `p.sem env ≤ q.sem env` in `Completion`. -/
theorem HProof.sound {Γ : Theory} {env : SemEnv} (hΓ : Models env Γ)
    {A : HType} {p q : HPred A} (d : HProof Γ p q) :
    p.sem env ≤ q.sem env := by
  induction d with
  | ax h => exact hΓ _ h
  | refl _ => exact le_rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | topIntro p =>
    exact ((p.classifies env).le_iff (classifies_topClass _)).mp fun _ _ => trivial
  | botElim p =>
    exact ((classifies_botClass _).le_iff (p.classifies env)).mp fun _ h => h.elim
  | andIntro _ _ ih₁ ih₂ =>
    rename_i A r p q _ _
    have h1 := ((r.classifies env).le_iff (p.classifies env)).mpr ih₁
    have h2 := ((r.classifies env).le_iff (q.classifies env)).mpr ih₂
    exact ((r.classifies env).le_iff ((p.classifies env).and (q.classifies env))).mp
      fun x hx => ⟨h1 x hx, h2 x hx⟩
  | andElimL p q =>
    exact (((p.classifies env).and (q.classifies env)).le_iff (p.classifies env)).mp fun _ h => h.1
  | andElimR p q =>
    exact (((p.classifies env).and (q.classifies env)).le_iff (q.classifies env)).mp fun _ h => h.2
  | orIntroL p q => exact le_sup_left
  | orIntroR p q => exact le_sup_right
  | orElim _ _ ih₁ ih₂ => exact sup_le ih₁ ih₂
  | implIntro _ ih =>
    rename_i A r p q _
    exact (and_impl_adjunction (r.classifies env) (p.classifies env) (q.classifies env)).mp ih
  | implElim _ ih =>
    rename_i A r p q _
    exact (and_impl_adjunction (r.classifies env) (p.classifies env) (q.classifies env)).mpr ih
  | pullMono m _ ih =>
    rename_i A B p q _
    have h := ((p.classifies env).le_iff (q.classifies env)).mpr ih
    exact ((classifies_pullback (p.classifies env) m.sem_encode).le_iff
      (classifies_pullback (q.classifies env) m.sem_encode)).mp fun x hx => h (m.fn x) hx
  | pullCompL m₁ m₂ p =>
    exact (pullbackClass_comp (p.classifies env) m₁.sem_encode m₂.sem_encode).le
  | pullCompR m₁ m₂ p =>
    exact (pullbackClass_comp (p.classifies env) m₁.sem_encode m₂.sem_encode).ge
  | pullMorEq h p =>
    rename_i A B m₁ m₂
    have h1 := classifies_pullback (p.classifies env) m₁.sem_encode
    have h2 := classifies_pullback (p.classifies env) m₂.sem_encode
    rw [h] at h1
    exact (h1.unique h2).le
  | pullTopR m =>
    exact (pullbackClass_top m.sem_encode).ge
  | pullImplL m p q =>
    exact (pullbackClass_impl (p.classifies env) (q.classifies env) m.sem_encode).ge
  | existsIntro _ ih =>
    rename_i A B p q _
    exact (existsFst_pullFst_adj (p.classifies env) (q.classifies env)).mpr ih
  | existsElim _ ih =>
    rename_i A B p q _
    exact (existsFst_pullFst_adj (p.classifies env) (q.classifies env)).mp ih
  | forallIntro _ ih =>
    rename_i A B q p _
    exact (pullFst_forallFst_adj (p.classifies env) (q.classifies env)).mp ih
  | forallElim _ ih =>
    rename_i A B q p _
    exact (pullFst_forallFst_adj (p.classifies env) (q.classifies env)).mpr ih
  | beckChevalleyForall m p =>
    exact (beckChevalley_forallFst (p.classifies env) m.sem_encode).ge
  | dne p =>
    exact (negClass_negClass (p.classifies env)).le
  | diamondBoxIntro r _ ih =>
    rename_i A d p q _
    exact (diamondOp_boxOp_adjunction (p.classifies env) (d.classifies env) (q.classifies env)
      (env.relValid r A).to₂).mp ih
  | diamondBoxElim r _ ih =>
    rename_i A d p q _
    exact (diamondOp_boxOp_adjunction (p.classifies env) (d.classifies env) (q.classifies env)
      (env.relValid r A).to₂).mpr ih
  | igClosed r d =>
    rename_i A
    exact igClass_box_closed (d.classifies env) (env.relValid r A)
  | igInduct r _ ih =>
    rename_i A d q _
    exact igClass_box_induct (d.classifies env) (env.relValid r A) (q.classifies env) ih
  | natInduct _ _ ih₁ ih₂ =>
    rename_i q _ _
    exact nat_algebraic_induct (q.classifies env) ih₁ ih₂
  | natProdSndInduct _ _ ih₁ ih₂ =>
    rename_i q _ _
    exact natProd_snd_induct (q.classifies env) ih₁ ih₂

/-! ## Derived syntactic rules inside `HProof` -/

/-- Syntactic commutativity of `and`. -/
def HProof.andComm {Γ : Theory} {A : HType}
    (p q : HPred A) : HProof Γ (.and p q) (.and q p) :=
  .andIntro (.andElimR p q) (.andElimL p q)

/-- Syntactic monotonicity of `and`. -/
def HProof.andMono {Γ : Theory} {A : HType} {p₁ p₂ q₁ q₂ : HPred A}
    (d₁ : HProof Γ p₁ p₂) (d₂ : HProof Γ q₁ q₂) :
    HProof Γ (.and p₁ q₁) (.and p₂ q₂) :=
  .andIntro (.trans (.andElimL p₁ q₁) d₁) (.trans (.andElimR p₁ q₁) d₂)

/-- Syntactic modus ponens: `(p ⇒ q) ∧ p ≤ q`. -/
def HProof.mp {Γ : Theory} {A : HType} (p q : HPred A) : HProof Γ (.and (.impl p q) p) q :=
  .implElim (.refl (.impl p q))

/-- Syntactic `∀_{π₁}` counit: `π₁*(∀_{π₁} p) ≤ p`. -/
def HProof.forallCounit {Γ : Theory} {A B : HType}
    (p : HPred (.prod A B)) : HProof Γ (.pull (.fst A B) (.forallFst p)) p :=
  .forallElim (.refl (.forallFst p))

/-- Syntactic implication monotonicity in the consequent. -/
def HProof.implMonoR {Γ : Theory} {A : HType} {p q₁ q₂ : HPred A} (d : HProof Γ q₁ q₂) :
    HProof Γ (.impl p q₁) (.impl p q₂) :=
  .implIntro (.trans (.mp p q₁) d)

/-- Syntactic implication antitonicity in the antecedent. -/
def HProof.implAntiL {Γ : Theory} {A : HType} {p₁ p₂ q : HPred A} (d : HProof Γ p₁ p₂) :
    HProof Γ (.impl p₂ q) (.impl p₁ q) :=
  .implIntro (.trans (.andMono (.refl _) d) (.mp p₂ q))

/-- Syntactic law of excluded middle (`top ≤ p ∨ ¬p`) derived from `dne`. -/
def HProof.lem {Γ : Theory} {A : HType} (p : HPred A) :
    HProof Γ (.top A) (.or p (.impl p (.bot A))) :=
  let np : HPred A := .impl p (.bot A)
  let por : HPred A := .or p np
  let npor : HPred A := .impl por (.bot A)
  -- `npor ∧ p ≤ bot` so `npor ≤ np ≤ por`
  let h1 : HProof Γ npor np :=
    .implIntro (.trans (.andMono (.refl npor) (.orIntroL p np)) (.mp por (.bot A)))
  let h2 : HProof Γ npor (.bot A) :=
    .trans (.andIntro (.refl npor) (.trans h1 (.orIntroR p np))) (.mp por (.bot A))
  let h3 : HProof Γ (.top A) (.impl npor (.bot A)) :=
    .implIntro (.trans (.andElimR (.top A) npor) h2)
  .trans h3 (.dne por)

/-- Syntactic monotonicity of `boxRel` derived purely from `diamondRel ⊣ boxRel`. -/
def HProof.boxMono {Γ : Theory} {A : HType} (r : ℕ) (d : HPred A) {p q : HPred A}
    (h : HProof Γ p q) : HProof Γ (.boxRel r d p) (.boxRel r d q) :=
  .diamondBoxIntro r (.trans (.diamondBoxElim r (.refl (.boxRel r d p))) h)

/-- Syntactic monotonicity of `ig` into its base domain: `ig r d ≤ d` (2 steps!). -/
def HProof.igSubset {Γ : Theory} {A : HType} (r : ℕ) (d : HPred A) :
    HProof Γ (.ig r d) d :=
  .igInduct r (.andElimL d (.boxRel r d d))

/-- Syntactic iterated inductive generation: `ig r₂ (ig r₁ d) ≤ d` in the finite Horn calculus. -/
def HProof.igIterSubset {Γ : Theory} {A : HType} (r₁ r₂ : ℕ) (d : HPred A) :
    HProof Γ (.ig r₂ (.ig r₁ d)) d :=
  .trans (.igSubset r₂ (.ig r₁ d)) (.igSubset r₁ d)

/-- **Syntactic nested lexicographic induction schema on `Nat × Nat`:**
derives `top ≤ q` inside `HProof` for any predicate `q : HPred (Nat × Nat)` from
three algebraic inequalities (base row, zero-column step, successor-column step). -/
def HProof.natLexInduct {Γ : Theory} (q : HPred (.prod .nat .nat))
    (hZeroRow : HProof Γ (.pull (.fst .nat .nat) .zero) q)
    (hStepZero : HProof Γ
      (.and (.pull (.snd .nat .nat) .zero) (.pull (.fst .nat .nat) (.forallFst q)))
      (.pull (.prodL .succ) q))
    (hStepSucc : HProof Γ
      (.and (.pull (.fst .nat .nat) (.forallFst q)) (.pull (.prodL .succ) q))
      (.pull (.prodR .succ) (.pull (.prodL .succ) q))) :
    HProof Γ (.top (.prod .nat .nat)) q :=
  let r := HPred.pull (.prodL .succ) q
  let allQ := HPred.forallFst q
  let u := HPred.pull (.fst .nat .nat) allQ
  let z₂ := HPred.pull (.snd .nat .nat) .zero
  let w := HPred.impl u r
  let hOuterBase : HProof Γ .zero allQ := .forallIntro hZeroRow
  let hInnerBase : HProof Γ z₂ w := .implIntro hStepZero
  let hWU_le_UR : HProof Γ (.and w u) (.and u r) := .andIntro (.andElimR w u) (.mp u r)
  let hW_le_implU_stepR : HProof Γ w (.impl u (.pull (.prodR .succ) r)) :=
    .implIntro (.trans hWU_le_UR hStepSucc)
  let hFstStepSnd : (HMor.comp (.fst .nat .nat) (.prodR .succ)).fn = (HMor.fst .nat .nat).fn := by
    funext ⟨m, n⟩; rfl
  let hStepSndU_le_U : HProof Γ (.pull (.prodR .succ) u) u :=
    .trans (.pullCompL (.prodR .succ) (.fst .nat .nat) allQ) (.pullMorEq hFstStepSnd allQ)
  let hInnerStep : HProof Γ w (.pull (.prodR .succ) w) :=
    .trans hW_le_implU_stepR
      (.trans (.implAntiL hStepSndU_le_U) (.pullImplL (.prodR .succ) u r))
  let hTop_le_W : HProof Γ (.top (.prod .nat .nat)) w :=
    .natProdSndInduct hInnerBase hInnerStep
  let hU_le_R : HProof Γ u r :=
    .trans (.andIntro (.topIntro u) (.refl u)) (.implElim hTop_le_W)
  let hOuterStep : HProof Γ allQ (.pull .succ allQ) :=
    .trans (.forallIntro hU_le_R) (.beckChevalleyForall .succ q)
  let hTopNat_le_All : HProof Γ (.top .nat) allQ :=
    .natInduct hOuterBase hOuterStep
  .trans (.pullTopR (.fst .nat .nat)) (.forallElim hTopNat_le_All)

/-! ## Formal separation of r.e. Horn derivability from semantic truth -/

/-- No recursively enumerable proof system (expressed as `∃ s, check n s = true`
for a primitive recursive proof checker `check`) can capture all semantic truths
in `Completion`: `inductiveSup_hard` detects the non-hyperarithmetical
coanalytic set `Trees.tableIndex`. -/
theorem semantic_truth_not_re :
    ∃ t : Term,
      let w := inductiveSup Set.univ (embed (Algebra.denote t))
      ∃ f : ℕ → ℕ, Primrec f ∧
        ¬ ∃ check : ℕ × ℕ → Prop, PrimrecPred check ∧
          ∀ n, app w (embed (ap Cuts.probe (num (f n)))) ≠ BOT ↔ ∃ s : ℕ, check (n, s) := by
  obtain ⟨t, ht⟩ := inductiveSup_hard
  obtain ⟨hdet, _⟩ := ht Set.univ (Set.subset_univ _)
  obtain ⟨f, hf, hiff⟩ := hdet _ Hstar.QLess.tableIndex_coanalytic
  refine ⟨t, f, hf, ?_⟩
  rintro ⟨check, hcheck, hdetp⟩
  have hcomp : Hstar.EffectiveHierarchy.Arithmetical
      (fun (_ : ℕ → ℕ) n => ∃ s : ℕ, check (n, s)) :=
    (Hstar.EffectiveHierarchy.Arithmetical.ofPrimrecPred hcheck).ex
  have harith : Hstar.EffectiveHierarchy.Arithmetical
      (fun (_ : ℕ → ℕ) n => n ∈ Hstar.QLess.Trees.tableIndex) :=
    hcomp.congr fun _ n => (hdetp n).symm.trans (hiff n)
  exact Hstar.QLess.tableIndex_not_hyperarithmetical
    ⟨harith.allSequences.congr fun _ => by simp,
      harith.neg.allSequences.congr fun _ => by simp⟩

end Hstar.Observation.Completion.HornCalc
