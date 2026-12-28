module

public import Hstar.Oracle.RelationAlgebra
import Hstar.Oracle.CompletedOrder

/-! # First-class relational Horn calculus without external relation tables

Defines a purely syntactic, finitely checkable relational Horn calculus
(`RType`, `RMor`, `MorEq`, `RPred`, `RelProof`) where:
- Binary relations are first-class predicates `RPred (A × B)` (zero external
  relation symbol table in `RelEnv`).
- Morphism equalities are proved inside a finite Cartesian equational judgment
  `MorEq` (zero metatheoretic Lean `Prop` side conditions).
- Relational operations (`converse`, `relComp`, `relDiamond`, `relBox`,
  `graph`, `predRel`), the modal adjunction `relDiamond ⊣ relBox`, graph
  totality, Peano induction (`natInduct`), second-coordinate induction
  (`natProdSndInduct`), and nested lexicographic induction (`natLexInduct`) are
  all **derived syntactically** from `igInduct`, Lawvere equality (`eqRefl`,
  `eqSubst`), and two ground Peano certificates (`peanoTheory`).
- Three kernel-reducible (`rfl`) metrics are tracked: rule steps (`steps`),
  endpoint predicate width (`predWidth`), and full subterm width (`termWidth`,
  counting every distinct sub-predicate and sub-morphism across the proof).
-/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion.RelHorn

open Hstar.Observation.Completion
open Hstar.ClosedLambda Hstar.TestingLogic Hstar.TestingLogic.Testable
open Hstar.PartrecCompiler (num)

local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "INR" => embed (Algebra.denote Term.inr)
local notation "S" => embed (Algebra.denote Term.s)

/-! ## Finite types, Cartesian morphisms, and syntactic morphism equality `MorEq` -/

/-- Simple product types generated from `Nat`. -/
inductive RType where
  | nat
  | prod (A B : RType)
  deriving DecidableEq, Repr

/-- Semantic carrier type of an `RType`. -/
abbrev RType.Carrier : RType → Type
  | .nat => ℕ
  | .prod A B => A.Carrier × B.Carrier

/-- Canonical `DiscreteTestable` structure of an `RType`. -/
def RType.testable : (A : RType) → DiscreteTestable A.Carrier
  | .nat => DiscreteTestable.nat
  | .prod A B => DiscreteTestable.prod A.testable B.testable

/-- Syntactic Cartesian morphisms over `Nat`. -/
inductive RMor : RType → RType → Type where
  | id (A : RType) : RMor A A
  | comp {A B C : RType} (g : RMor B C) (f : RMor A B) : RMor A C
  | fst (A B : RType) : RMor (.prod A B) A
  | snd (A B : RType) : RMor (.prod A B) B
  | pair {A B C : RType} (f : RMor A B) (g : RMor A C) : RMor A (.prod B C)
  | constNat (A : RType) (k : ℕ) : RMor A .nat
  | succ : RMor .nat .nat

/-- Derived Cartesian morphisms. -/
def RMor.swap (A B : RType) : RMor (.prod A B) (.prod B A) :=
  .pair (.snd A B) (.fst A B)

def RMor.diag (A : RType) : RMor A (.prod A A) :=
  .pair (.id A) (.id A)

def RMor.prodL {A' A B : RType} (f : RMor A' A) : RMor (.prod A' B) (.prod A B) :=
  .pair (.comp f (.fst A' B)) (.snd A' B)

def RMor.prodR {A B' B : RType} (g : RMor B' B) : RMor (.prod A B') (.prod A B) :=
  .pair (.fst A B') (.comp g (.snd A B'))

def RMor.compLeft (A B C : RType) : RMor (.prod (.prod A C) B) (.prod A B) :=
  .pair (.comp (.fst A C) (.fst (.prod A C) B)) (.snd (.prod A C) B)

def RMor.compRight (A B C : RType) : RMor (.prod (.prod A C) B) (.prod B C) :=
  .pair (.snd (.prod A C) B) (.comp (.snd A C) (.fst (.prod A C) B))

def RMor.eqProdL (A B : RType) : RMor (.prod (.prod A B) (.prod A B)) (.prod A A) :=
  .pair (.comp (.fst A B) (.fst (.prod A B) (.prod A B)))
    (.comp (.fst A B) (.snd (.prod A B) (.prod A B)))

def RMor.eqProdR (A B : RType) : RMor (.prod (.prod A B) (.prod A B)) (.prod B B) :=
  .pair (.comp (.snd A B) (.fst (.prod A B) (.prod A B)))
    (.comp (.snd A B) (.snd (.prod A B) (.prod A B)))

/-- Semantic function denoted by an `RMor`. -/
def RMor.fn : {A B : RType} → RMor A B → A.Carrier → B.Carrier
  | _, _, .id _ => _root_.id
  | _, _, .comp g f => g.fn ∘ f.fn
  | _, _, .fst _ _ => Prod.fst
  | _, _, .snd _ _ => Prod.snd
  | _, _, .pair f g => fun x => (f.fn x, g.fn x)
  | _, _, .constNat _ k => fun _ => k
  | _, _, .succ => Nat.succ

/-- Semantic completed combinator realizing an `RMor`. -/
def RMor.sem : {A B : RType} → RMor A B → Completion
  | _, _, .id _ => I
  | _, _, .comp g f => Completion.comp g.sem f.sem
  | _, _, .fst _ _ => embed fstProj
  | _, _, .snd _ _ => embed sndProj
  | _, _, .pair f g => pairMor f.sem g.sem
  | _, _, .constNat _ k => app K (embed (num k))
  | _, _, .succ => INR

theorem RMor.sem_encode {A B : RType} (m : RMor A B) (a : A.Carrier) :
    app m.sem (embed (A.testable.encode a)) = embed (B.testable.encode (m.fn a)) := by
  induction m with
  | id _ => exact identity_apply _
  | comp g f ihg ihf =>
    rw [RMor.sem, RMor.fn, Function.comp_apply, comp_apply, ihf a, ihg (f.fn a)]
  | fst A B => exact fstProj_encode A.testable.toTestable B.testable.toTestable a
  | snd A B => exact sndProj_encode A.testable.toTestable B.testable.toTestable a
  | pair f g ihf ihg =>
    exact pairMor_encode (T₁ := _) (T₂ := _) (T₃ := _) ihf ihg a
  | constNat A k =>
    rw [RMor.sem, RMor.fn, k_apply]
    change embed (num k) = embed (numeral k)
    rw [Reach.numeral_eq]
  | succ =>
    rw [RMor.sem, RMor.fn]
    change app INR (embed (numeral a)) = embed (numeral (a + 1))
    rw [Reach.numeral_eq, Reach.numeral_eq, app_embed]; rfl

/-- Purely syntactic finite Cartesian morphism equality (zero Lean `Prop` side conditions). -/
inductive MorEq : {A B : RType} → RMor A B → RMor A B → Type where
  | refl {A B : RType} (f : RMor A B) : MorEq f f
  | symm {A B : RType} {f g : RMor A B} : MorEq f g → MorEq g f
  | trans {A B : RType} {f g h : RMor A B} : MorEq f g → MorEq g h → MorEq f h
  | compCongr {A B C : RType} {g₁ g₂ : RMor B C} {f₁ f₂ : RMor A B} :
      MorEq g₁ g₂ → MorEq f₁ f₂ → MorEq (.comp g₁ f₁) (.comp g₂ f₂)
  | pairCongr {A B C : RType} {f₁ f₂ : RMor A B} {g₁ g₂ : RMor A C} :
      MorEq f₁ f₂ → MorEq g₁ g₂ → MorEq (.pair f₁ g₁) (.pair f₂ g₂)
  | compIdL {A B : RType} (f : RMor A B) : MorEq (.comp (.id B) f) f
  | compIdR {A B : RType} (f : RMor A B) : MorEq (.comp f (.id A)) f
  | compAssoc {A B C D : RType} (h : RMor C D) (g : RMor B C) (f : RMor A B) :
      MorEq (.comp (.comp h g) f) (.comp h (.comp g f))
  | fstPair {A B C : RType} (f : RMor A B) (g : RMor A C) :
      MorEq (.comp (.fst B C) (.pair f g)) f
  | sndPair {A B C : RType} (f : RMor A B) (g : RMor A C) :
      MorEq (.comp (.snd B C) (.pair f g)) g
  | pairEta (A B : RType) : MorEq (.pair (.fst A B) (.snd A B)) (.id (.prod A B))
  | pairComp {A B C D : RType} (f : RMor B C) (g : RMor B D) (h : RMor A B) :
      MorEq (.comp (.pair f g) h) (.pair (.comp f h) (.comp g h))
  | constComp {A B : RType} (k : ℕ) (f : RMor A B) :
      MorEq (.comp (.constNat B k) f) (.constNat A k)

theorem MorEq.sound {A B : RType} {f g : RMor A B} (e : MorEq f g) : f.fn = g.fn := by
  induction e with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | compCongr _ _ ihg ihf => funext x; rw [RMor.fn, RMor.fn, ihg, ihf]
  | pairCongr _ _ ihf ihg => funext x; change (_, _) = (_, _); rw [ihf, ihg]
  | compIdL _ => rfl
  | compIdR _ => rfl
  | compAssoc _ _ _ => rfl
  | fstPair _ _ => rfl
  | sndPair _ _ => rfl
  | pairEta _ _ => funext ⟨_, _⟩; rfl
  | pairComp _ _ _ => rfl
  | constComp _ _ => rfl

/-- Useful syntactic `MorEq` lemmas. -/
def MorEq.swapSwap (A B : RType) :
    MorEq (.comp (.swap B A) (.swap A B)) (.id (.prod A B)) :=
  .trans (.pairComp (.snd B A) (.fst B A) (.swap A B))
    (.trans (.pairCongr (.sndPair (.snd A B) (.fst A B)) (.fstPair (.snd A B) (.fst A B)))
      (.pairEta A B))

def MorEq.fstSwap (A B : RType) : MorEq (.comp (.fst B A) (.swap A B)) (.snd A B) :=
  .fstPair (.snd A B) (.fst A B)

def MorEq.sndSwap (A B : RType) : MorEq (.comp (.snd B A) (.swap A B)) (.fst A B) :=
  .sndPair (.snd A B) (.fst A B)

def MorEq.fstProdR {A B' B : RType} (g : RMor B' B) :
    MorEq (.comp (.fst A B) (.prodR g)) (.fst A B') :=
  .fstPair (.fst A B') (.comp g (.snd A B'))

def MorEq.sndProdR {A B' B : RType} (g : RMor B' B) :
    MorEq (.comp (.snd A B) (.prodR g)) (.comp g (.snd A B')) :=
  .sndPair (.fst A B') (.comp g (.snd A B'))

def MorEq.fstProdL {A' A B : RType} (f : RMor A' A) :
    MorEq (.comp (.fst A B) (.prodL f)) (.comp f (.fst A' B)) :=
  .fstPair (.comp f (.fst A' B)) (.snd A' B)

def MorEq.sndProdL {A' A B : RType} (f : RMor A' A) :
    MorEq (.comp (.snd A B) (.prodL f)) (.snd A' B) :=
  .sndPair (.comp f (.fst A' B)) (.snd A' B)

def MorEq.prodRSwap {A B' B : RType} (g : RMor B' B) :
    MorEq (.comp (.prodR (A := A) g) (.swap B' A)) (.comp (.swap B A) (.prodL (B := A) g)) :=
  let lhs : MorEq (.comp (.prodR (A := A) g) (.swap B' A))
      (.pair (.snd B' A) (.comp g (.fst B' A))) :=
    .trans (.pairComp (.fst A B') (.comp g (.snd A B')) (.swap B' A))
      (.pairCongr (.fstSwap B' A)
        (.trans (.compAssoc g (.snd A B') (.swap B' A))
          (.compCongr (.refl g) (.sndSwap B' A))))
  let rhs : MorEq (.comp (.swap B A) (.prodL (B := A) g))
      (.pair (.snd B' A) (.comp g (.fst B' A))) :=
    .trans (.pairComp (.snd B A) (.fst B A) (.prodL g))
      (.pairCongr (.sndProdL g) (.fstProdL g))
  .trans lhs (.symm rhs)

/-! ## First-class relational predicates `RPred` and structural keys -/

/-- Syntactic predicate and relation expressions (`Rel(A, B) = RPred (.prod A B)`).
No external relation symbol table: `ig d r` takes a first-class predicate `r : RPred (A × A)`. -/
inductive RPred : RType → Type where
  | atom (sym : ℕ) (A : RType) : RPred A
  | bot (A : RType) : RPred A
  | top (A : RType) : RPred A
  | zero : RPred .nat
  | eq (A : RType) : RPred (.prod A A)
  | and {A : RType} (p q : RPred A) : RPred A
  | or {A : RType} (p q : RPred A) : RPred A
  | impl {A : RType} (p q : RPred A) : RPred A
  | pull {A B : RType} (m : RMor A B) (p : RPred B) : RPred A
  | existsFst {A B : RType} (p : RPred (.prod A B)) : RPred A
  | forallFst {A B : RType} (p : RPred (.prod A B)) : RPred A
  | ig {A : RType} (d : RPred A) (r : RPred (.prod A A)) : RPred A

/-- Derived first-class relational operations (zero extra primitives). -/
def RPred.converse {A B : RType} (r : RPred (.prod A B)) : RPred (.prod B A) :=
  .pull (.swap B A) r

def RPred.relComp {A B C : RType} (r : RPred (.prod A B)) (s : RPred (.prod B C)) :
    RPred (.prod A C) :=
  .existsFst (.and (.pull (.compLeft A B C) r) (.pull (.compRight A B C) s))

def RPred.relDiamond {A B : RType} (r : RPred (.prod A B)) (p : RPred A) : RPred B :=
  .existsFst (.and (.pull (.snd B A) p) (.converse r))

def RPred.relBox {A B : RType} (r : RPred (.prod A B)) (q : RPred B) : RPred A :=
  .forallFst (.impl r (.pull (.snd A B) q))

def RPred.relBoxIn {A : RType} (d : RPred A) (r : RPred (.prod A A)) (q : RPred A) : RPred A :=
  .relBox (.and r (.pull (.snd A A) d)) q

def RPred.graph {A B : RType} (m : RMor A B) : RPred (.prod A B) :=
  .pull (.prodL m) (.eq B)

/-- Predecessor relation `predRel(m, n) ↔ m = n + 1` derived from `eq .nat` and `succ`. -/
def RPred.predRel : RPred (.prod .nat .nat) :=
  .pull (.prodR .succ) (.eq .nat)

/-- Unindexed structural keys with kernel-reducible `DecidableEq` for width metrics. -/
inductive RMorKey where
  | id (A : RType)
  | comp (g f : RMorKey)
  | fst (A B : RType)
  | snd (A B : RType)
  | pair (f g : RMorKey)
  | constNat (A : RType) (k : ℕ)
  | succ
  deriving DecidableEq, Repr

inductive RPredKey where
  | atom (sym : ℕ) (A : RType)
  | bot (A : RType)
  | top (A : RType)
  | zero
  | eq (A : RType)
  | and (p q : RPredKey)
  | or (p q : RPredKey)
  | impl (p q : RPredKey)
  | pull (m : RMorKey) (p : RPredKey)
  | existsFst (p : RPredKey)
  | forallFst (p : RPredKey)
  | ig (d r : RPredKey)
  deriving DecidableEq, Repr

/-- Combined subterm key (counting both predicate AND morphism subexpressions). -/
inductive TermKey where
  | pred (p : RPredKey)
  | mor (m : RMorKey)
  deriving DecidableEq, Repr

def RMor.key : {A B : RType} → RMor A B → RMorKey
  | _, _, .id A => .id A
  | _, _, .comp g f => .comp g.key f.key
  | _, _, .fst A B => .fst A B
  | _, _, .snd A B => .snd A B
  | _, _, .pair f g => .pair f.key g.key
  | _, _, .constNat A k => .constNat A k
  | _, _, .succ => .succ

def RPred.key : {A : RType} → RPred A → RPredKey
  | _, .atom sym A => .atom sym A
  | _, .bot A => .bot A
  | _, .top A => .top A
  | _, .zero => .zero
  | _, .eq A => .eq A
  | _, .and p q => .and p.key q.key
  | _, .or p q => .or p.key q.key
  | _, .impl p q => .impl p.key q.key
  | _, .pull m p => .pull m.key p.key
  | _, .existsFst p => .existsFst p.key
  | _, .forallFst p => .forallFst p.key
  | _, .ig d r => .ig d.key r.key

/-- Base-4 digit for shallow, zero-append trie encoding. -/
inductive Quad where
  | q0 | q1 | q2 | q3

/-- Prefix-free base-4 encoding of `ℕ` using an accumulator (no `++`). -/
def natQuads : ℕ → List Quad → List Quad
  | 0, acc => .q0 :: acc
  | n + 1, acc => .q1 :: natQuads n acc

/-- Prefix-free base-4 encoding of `RType` (1 digit per constructor, no `++`). -/
def RType.quads : RType → List Quad → List Quad
  | .nat, acc => .q0 :: acc
  | .prod a b, acc => .q1 :: a.quads (b.quads acc)

/-- Prefix-free base-4 encoding of `RMorKey` (2 digits per constructor, no `++`). -/
def RMorKey.quads : RMorKey → List Quad → List Quad
  | .id a, acc => .q0 :: .q0 :: a.quads acc
  | .comp g f, acc => .q0 :: .q1 :: g.quads (f.quads acc)
  | .fst a b, acc => .q0 :: .q2 :: a.quads (b.quads acc)
  | .snd a b, acc => .q0 :: .q3 :: a.quads (b.quads acc)
  | .pair f g, acc => .q1 :: .q0 :: f.quads (g.quads acc)
  | .constNat a k, acc => .q1 :: .q1 :: a.quads (natQuads k acc)
  | .succ, acc => .q1 :: .q2 :: acc

/-- Prefix-free base-4 encoding of `RPredKey` (2 digits per constructor, no `++`). -/
def RPredKey.quads : RPredKey → List Quad → List Quad
  | .atom s a, acc => .q0 :: .q0 :: natQuads s (a.quads acc)
  | .bot a, acc => .q0 :: .q1 :: a.quads acc
  | .top a, acc => .q0 :: .q2 :: a.quads acc
  | .zero, acc => .q0 :: .q3 :: acc
  | .eq a, acc => .q1 :: .q0 :: a.quads acc
  | .and p q, acc => .q1 :: .q1 :: p.quads (q.quads acc)
  | .or p q, acc => .q1 :: .q2 :: p.quads (q.quads acc)
  | .impl p q, acc => .q1 :: .q3 :: p.quads (q.quads acc)
  | .pull m p, acc => .q2 :: .q0 :: m.quads (p.quads acc)
  | .existsFst p, acc => .q2 :: .q1 :: p.quads acc
  | .forallFst p, acc => .q2 :: .q2 :: p.quads acc
  | .ig d r, acc => .q2 :: .q3 :: d.quads (r.quads acc)

/-- Prefix-free base-4 encoding of `TermKey`. -/
def TermKey.quads : TermKey → List Quad → List Quad
  | .pred p, acc => .q0 :: p.quads acc
  | .mor m, acc => .q1 :: m.quads acc

def Quad.beq : Quad → Quad → Bool
  | .q0, .q0 | .q1, .q1 | .q2, .q2 | .q3, .q3 => true
  | _, _ => false

def quadsEq : List Quad → List Quad → Bool
  | [], [] => true
  | x :: xs, y :: ys => x.beq y && quadsEq xs ys
  | _, _ => false

/-- Compressed 4-way Patricia trie for fast, shallow kernel-reducible deduplication. -/
inductive QuadTrie where
  | empty
  | leaf (ks : List Quad)
  | branch (here : Bool) (c0 c1 c2 c3 : QuadTrie)

def QuadTrie.setChild : QuadTrie → Quad → QuadTrie → QuadTrie
  | .branch h _ b x d, .q0, c => .branch h c b x d
  | .branch h a _ x d, .q1, c => .branch h a c x d
  | .branch h a b _ d, .q2, c => .branch h a b c d
  | .branch h a b x _, .q3, c => .branch h a b x c
  | t, _, _ => t

def QuadTrie.singleBranch (here : Bool) (q : Quad) (c : QuadTrie) : QuadTrie :=
  match q with
  | .q0 => .branch here c .empty .empty .empty
  | .q1 => .branch here .empty c .empty .empty
  | .q2 => .branch here .empty .empty c .empty
  | .q3 => .branch here .empty .empty .empty c

def QuadTrie.insertSplit : List Quad → List Quad → QuadTrie
  | [], [] => .leaf []
  | [], q :: r => QuadTrie.singleBranch true q (.leaf r)
  | q :: r, [] => QuadTrie.singleBranch true q (.leaf r)
  | .q0 :: r₁, .q0 :: r₂ => .branch false (QuadTrie.insertSplit r₁ r₂) .empty .empty .empty
  | .q1 :: r₁, .q1 :: r₂ => .branch false .empty (QuadTrie.insertSplit r₁ r₂) .empty .empty
  | .q2 :: r₁, .q2 :: r₂ => .branch false .empty .empty (QuadTrie.insertSplit r₁ r₂) .empty
  | .q3 :: r₁, .q3 :: r₂ => .branch false .empty .empty .empty (QuadTrie.insertSplit r₁ r₂)
  | q₁ :: r₁, q₂ :: r₂ => (QuadTrie.singleBranch false q₂ (.leaf r₂)).setChild q₁ (.leaf r₁)

def QuadTrie.insert : List Quad → QuadTrie → QuadTrie
  | ks, .empty => .leaf ks
  | ks, .leaf ks' => if quadsEq ks ks' then .leaf ks' else QuadTrie.insertSplit ks ks'
  | [], .branch _ a b c d => .branch true a b c d
  | .q0 :: r, .branch h a b c d => .branch h (a.insert r) b c d
  | .q1 :: r, .branch h a b c d => .branch h a (b.insert r) c d
  | .q2 :: r, .branch h a b c d => .branch h a b (c.insert r) d
  | .q3 :: r, .branch h a b c d => .branch h a b c (d.insert r)

def QuadTrie.singleton (ks : List Quad) : QuadTrie := .leaf ks

def QuadTrie.union : QuadTrie → QuadTrie → QuadTrie
  | .empty, t => t
  | t, .empty => t
  | .leaf ks, t => t.insert ks
  | t, .leaf ks => t.insert ks
  | .branch h₁ a₁ b₁ c₁ d₁, .branch h₂ a₂ b₂ c₂ d₂ =>
    .branch (h₁ || h₂) (a₁.union a₂) (b₁.union b₂) (c₁.union c₂) (d₁.union d₂)

def QuadTrie.size : QuadTrie → ℕ
  | .empty => 0
  | .leaf _ => 1
  | .branch false a b c d => Nat.add (Nat.add a.size b.size) (Nat.add c.size d.size)
  | .branch true a b c d => Nat.succ (Nat.add (Nat.add a.size b.size) (Nat.add c.size d.size))

def RMorKey.subtermTrie : RMorKey → QuadTrie
  | k@(.id _) | k@(.fst _ _) | k@(.snd _ _) | k@(.constNat _ _) | k@.succ =>
    QuadTrie.singleton ((TermKey.mor k).quads [])
  | k@(.comp g f) =>
    (QuadTrie.singleton ((TermKey.mor k).quads [])).union (g.subtermTrie.union f.subtermTrie)
  | k@(.pair f g) =>
    (QuadTrie.singleton ((TermKey.mor k).quads [])).union (f.subtermTrie.union g.subtermTrie)

def RPredKey.subtermTrie : RPredKey → QuadTrie
  | k@(.atom _ _) | k@(.bot _) | k@(.top _) | k@.zero | k@(.eq _) =>
    QuadTrie.singleton ((TermKey.pred k).quads [])
  | k@(.and p q) | k@(.or p q) | k@(.impl p q) | k@(.ig p q) =>
    (QuadTrie.singleton ((TermKey.pred k).quads [])).union (p.subtermTrie.union q.subtermTrie)
  | k@(.pull m p) =>
    (QuadTrie.singleton ((TermKey.pred k).quads [])).union (m.subtermTrie.union p.subtermTrie)
  | k@(.existsFst p) | k@(.forallFst p) =>
    (QuadTrie.singleton ((TermKey.pred k).quads [])).union p.subtermTrie

/-! ## Semantics in `Hstar.Observation.Completion` (zero external relation table!) -/

/-- Semantic environment interpreting ONLY atomic predicates (relations are predicates on `A × B`). -/
structure RelEnv where
  prop : (sym : ℕ) → (A : RType) → A.Carrier → Prop
  cls : (sym : ℕ) → (A : RType) → Completion
  valid : ∀ sym A, Classifies A.testable.toTestable (prop sym A) (cls sym A)

def RPred.prop (env : RelEnv) : {A : RType} → RPred A → A.Carrier → Prop
  | _, .atom sym A => env.prop sym A
  | _, .bot _ => fun _ => False
  | _, .top _ => fun _ => True
  | _, .zero => fun n => n = 0
  | _, .eq _ => fun p => p.1 = p.2
  | _, .and p q => fun x => p.prop env x ∧ q.prop env x
  | _, .or p q => fun x => p.prop env x ∨ q.prop env x
  | _, .impl p q => fun x => p.prop env x → q.prop env x
  | _, .pull m p => fun x => p.prop env (m.fn x)
  | _, .existsFst p => fun a => ∃ b, p.prop env (a, b)
  | _, .forallFst p => fun a => ∀ b, p.prop env (a, b)
  | _, .ig d r => AccIn (d.prop env) (fun y x => r.prop env (x, y))

def RPred.sem (env : RelEnv) : {A : RType} → RPred A → Completion
  | _, .atom sym A => env.cls sym A
  | _, .bot A => botClass A.testable
  | _, .top A => topClass A.testable.toTestable
  | _, .zero => zeroClass
  | _, .eq A => eqClass A.testable
  | _, .and p q => app (app S (p.sem env)) (q.sem env)
  | _, .or p q => p.sem env ⊔ q.sem env
  | _, .impl (A := A) p q => implClass A.testable (p.sem env) (q.sem env)
  | _, .pull (A := A) m p => pullbackClass A.testable.toTestable m.sem (p.sem env)
  | _, .existsFst (A := A) (B := B) p =>
      Completion.existsFst A.testable B.testable.toTestable (p.sem env)
  | _, .forallFst (A := A) (B := B) p =>
      Completion.forallFst A.testable B.testable (p.sem env)
  | _, .ig (A := A) d r => igPred A.testable (d.sem env) (r.sem env)

theorem RPred.classifies (env : RelEnv) :
    {A : RType} → (p : RPred A) → Classifies A.testable.toTestable (p.prop env) (p.sem env)
  | _, .atom sym A => env.valid sym A
  | _, .bot A => classifies_botClass A.testable
  | _, .top A => classifies_topClass A.testable.toTestable
  | _, .zero => classifies_zeroClass
  | _, .eq A => classifies_eqClass A.testable
  | _, .and p q => (p.classifies env).and (q.classifies env)
  | _, .or p q => (p.classifies env).sup (q.classifies env)
  | _, .impl p q => classifies_implClass (p.classifies env) (q.classifies env)
  | _, .pull (A := A) (B := B) m p =>
      classifies_pullback (T₁ := A.testable.toTestable) (T₂ := B.testable.toTestable)
        (p.classifies env) m.sem_encode
  | _, .existsFst p => classifies_existsFst (p.classifies env)
  | _, .forallFst p => classifies_forallFst (p.classifies env)
  | _, .ig d r => classifies_igPred (d.classifies env) (r.classifies env)

/-! ## Finite syntactic relational Horn proof trees `RelProof` -/

abbrev RelTheory := List (Σ A : RType, RPred A × RPred A)

/-- Purely syntactic relational Horn derivations with zero external relation table,
zero Lean `Prop` side conditions, and zero built-in Peano induction primitives. -/
inductive RelProof (Γ : RelTheory) : {A : RType} → RPred A → RPred A → Type where
  | ax {A : RType} {p q : RPred A} (h : ⟨A, (p, q)⟩ ∈ Γ) : RelProof Γ p q
  | refl {A : RType} (p : RPred A) : RelProof Γ p p
  | trans {A : RType} {p q r : RPred A} : RelProof Γ p q → RelProof Γ q r → RelProof Γ p r
  | topIntro {A : RType} (p : RPred A) : RelProof Γ p (.top A)
  | botElim {A : RType} (p : RPred A) : RelProof Γ (.bot A) p
  | andIntro {A : RType} {r p q : RPred A} : RelProof Γ r p → RelProof Γ r q → RelProof Γ r (.and p q)
  | andElimL {A : RType} (p q : RPred A) : RelProof Γ (.and p q) p
  | andElimR {A : RType} (p q : RPred A) : RelProof Γ (.and p q) q
  | orIntroL {A : RType} (p q : RPred A) : RelProof Γ p (.or p q)
  | orIntroR {A : RType} (p q : RPred A) : RelProof Γ q (.or p q)
  | orElim {A : RType} {p q r : RPred A} : RelProof Γ p r → RelProof Γ q r → RelProof Γ (.or p q) r
  | implIntro {A : RType} {r p q : RPred A} : RelProof Γ (.and r p) q → RelProof Γ r (.impl p q)
  | implElim {A : RType} {r p q : RPred A} : RelProof Γ r (.impl p q) → RelProof Γ (.and r p) q
  | dne {A : RType} (p : RPred A) : RelProof Γ (.impl (.impl p (.bot A)) (.bot A)) p
  | pullMono {A B : RType} (m : RMor A B) {p q : RPred B} :
      RelProof Γ p q → RelProof Γ (.pull m p) (.pull m q)
  | pullIdL {A : RType} (p : RPred A) : RelProof Γ (.pull (.id A) p) p
  | pullIdR {A : RType} (p : RPred A) : RelProof Γ p (.pull (.id A) p)
  | pullCompL {A B C : RType} (m₁ : RMor A B) (m₂ : RMor B C) (p : RPred C) :
      RelProof Γ (.pull m₁ (.pull m₂ p)) (.pull (.comp m₂ m₁) p)
  | pullCompR {A B C : RType} (m₁ : RMor A B) (m₂ : RMor B C) (p : RPred C) :
      RelProof Γ (.pull (.comp m₂ m₁) p) (.pull m₁ (.pull m₂ p))
  | pullMorEq {A B : RType} {m₁ m₂ : RMor A B} (e : MorEq m₁ m₂) (p : RPred B) :
      RelProof Γ (.pull m₁ p) (.pull m₂ p)
  | pullTopR {A B : RType} (m : RMor A B) : RelProof Γ (.top A) (.pull m (.top B))
  | pullBotL {A B : RType} (m : RMor A B) : RelProof Γ (.pull m (.bot B)) (.bot A)
  | pullAndL {A B : RType} (m : RMor A B) (p q : RPred B) :
      RelProof Γ (.and (.pull m p) (.pull m q)) (.pull m (.and p q))
  | pullImplL {A B : RType} (m : RMor A B) (p q : RPred B) :
      RelProof Γ (.impl (.pull m p) (.pull m q)) (.pull m (.impl p q))
  | eqRefl (A : RType) : RelProof Γ (.top A) (.pull (.diag A) (.eq A))
  | eqSubst {A : RType} (p : RPred A) :
      RelProof Γ (.and (.eq A) (.pull (.snd A A) p)) (.pull (.fst A A) p)
  | eqProd (A B : RType) :
      RelProof Γ (.and (.pull (.eqProdL A B) (.eq A)) (.pull (.eqProdR A B) (.eq B)))
        (.eq (.prod A B))
  | existsIntro {A B : RType} {p : RPred (.prod A B)} {q : RPred A} :
      RelProof Γ p (.pull (.fst A B) q) → RelProof Γ (.existsFst p) q
  | existsElim {A B : RType} {p : RPred (.prod A B)} {q : RPred A} :
      RelProof Γ (.existsFst p) q → RelProof Γ p (.pull (.fst A B) q)
  | forallIntro {A B : RType} {q : RPred A} {p : RPred (.prod A B)} :
      RelProof Γ (.pull (.fst A B) q) p → RelProof Γ q (.forallFst p)
  | forallElim {A B : RType} {q : RPred A} {p : RPred (.prod A B)} :
      RelProof Γ q (.forallFst p) → RelProof Γ (.pull (.fst A B) q) p
  | beckChevalleyForall {A' A B : RType} (m : RMor A' A) (p : RPred (.prod A B)) :
      RelProof Γ (.forallFst (.pull (.prodL m) p)) (.pull m (.forallFst p))
  | beckChevalleyExists {A' A B : RType} (m : RMor A' A) (p : RPred (.prod A B)) :
      RelProof Γ (.pull m (.existsFst p)) (.existsFst (.pull (.prodL m) p))
  | igClosed {A : RType} (d : RPred A) (r : RPred (.prod A A)) :
      RelProof Γ (.and d (.relBoxIn d r (.ig d r))) (.ig d r)
  | igInduct {A : RType} {d q : RPred A} {r : RPred (.prod A A)} :
      RelProof Γ (.and d (.relBoxIn d r q)) q → RelProof Γ (.ig d r) q

/-! ## Computable kernel-reducible metrics: steps, predicate width, and full subterm width -/

/-- Total rule applications in a derivation tree. -/
def RelProof.steps {Γ : RelTheory} {A : RType} {p q : RPred A} : RelProof Γ p q → ℕ
  | .ax _ | .refl _ | .topIntro _ | .botElim _ | .andElimL _ _ | .andElimR _ _
  | .orIntroL _ _ | .orIntroR _ _ | .dne _ | .pullIdL _ | .pullIdR _
  | .pullCompL _ _ _ | .pullCompR _ _ _ | .pullMorEq _ _ | .pullTopR _ | .pullBotL _
  | .pullAndL _ _ _ | .pullImplL _ _ _ | .eqRefl _ | .eqSubst _ | .eqProd _ _
  | .beckChevalleyForall _ _ | .beckChevalleyExists _ _ | .igClosed _ _ => 1
  | .implIntro d | .implElim d | .pullMono _ d | .existsIntro d | .existsElim d
  | .forallIntro d | .forallElim d | .igInduct d => 1 + d.steps
  | .trans d₁ d₂ | .andIntro d₁ d₂ | .orElim d₁ d₂ => 1 + d₁.steps + d₂.steps

/-- Trie of distinct judgment-endpoint predicate keys in a derivation tree. -/
def RelProof.predTrie {Γ : RelTheory} {A : RType} {p q : RPred A} : RelProof Γ p q → QuadTrie
  | .ax _ | .refl _ | .topIntro _ | .botElim _ | .andElimL _ _ | .andElimR _ _
  | .orIntroL _ _ | .orIntroR _ _ | .dne _ | .pullIdL _ | .pullIdR _
  | .pullCompL _ _ _ | .pullCompR _ _ _ | .pullMorEq _ _ | .pullTopR _ | .pullBotL _
  | .pullAndL _ _ _ | .pullImplL _ _ _ | .eqRefl _ | .eqSubst _ | .eqProd _ _
  | .beckChevalleyForall _ _ | .beckChevalleyExists _ _ | .igClosed _ _ =>
    (QuadTrie.singleton (p.key.quads [])).union (QuadTrie.singleton (q.key.quads []))
  | .implIntro d | .implElim d | .pullMono _ d | .existsIntro d | .existsElim d
  | .forallIntro d | .forallElim d | .igInduct d =>
    ((QuadTrie.singleton (p.key.quads [])).union (QuadTrie.singleton (q.key.quads []))).union
      d.predTrie
  | .trans d₁ d₂ | .andIntro d₁ d₂ | .orElim d₁ d₂ =>
    ((QuadTrie.singleton (p.key.quads [])).union (QuadTrie.singleton (q.key.quads []))).union
      (d₁.predTrie.union d₂.predTrie)

/-- Trie of distinct sub-predicates and sub-morphisms across a derivation tree. -/
def RelProof.termTrie {Γ : RelTheory} {A : RType} {p q : RPred A} : RelProof Γ p q → QuadTrie
  | .ax _ | .refl _ | .topIntro _ | .botElim _ | .andElimL _ _ | .andElimR _ _
  | .orIntroL _ _ | .orIntroR _ _ | .dne _ | .pullIdL _ | .pullIdR _
  | .pullCompL _ _ _ | .pullCompR _ _ _ | .pullMorEq _ _ | .pullTopR _ | .pullBotL _
  | .pullAndL _ _ _ | .pullImplL _ _ _ | .eqRefl _ | .eqSubst _ | .eqProd _ _
  | .beckChevalleyForall _ _ | .beckChevalleyExists _ _ | .igClosed _ _ =>
    p.key.subtermTrie.union q.key.subtermTrie
  | .implIntro d | .implElim d | .pullMono _ d | .existsIntro d | .existsElim d
  | .forallIntro d | .forallElim d | .igInduct d =>
    (p.key.subtermTrie.union q.key.subtermTrie).union d.termTrie
  | .trans d₁ d₂ | .andIntro d₁ d₂ | .orElim d₁ d₂ =>
    (p.key.subtermTrie.union q.key.subtermTrie).union (d₁.termTrie.union d₂.termTrie)

/-- Predicate width: number of distinct syntactic predicate endpoints in a derivation. -/
def RelProof.predWidth {Γ : RelTheory} {A : RType} {p q : RPred A} (d : RelProof Γ p q) : ℕ :=
  d.predTrie.size

/-- Full subterm width: total distinct sub-predicates and sub-morphisms across the proof. -/
def RelProof.termWidth {Γ : RelTheory} {A : RType} {p q : RPred A} (d : RelProof Γ p q) : ℕ :=
  d.termTrie.size

/-! ## Soundness in `Hstar.Observation.Completion` -/

def RelModels (env : RelEnv) (Γ : RelTheory) : Prop :=
  ∀ e ∈ Γ, e.2.1.sem env ≤ e.2.2.sem env

/-- **Soundness of the first-class relational Horn calculus:**
every syntactic derivation `RelProof Γ p q` validates `p.sem env ≤ q.sem env` in `Completion`. -/
theorem RelProof.sound {Γ : RelTheory} {env : RelEnv} (hΓ : RelModels env Γ)
    {A : RType} {p q : RPred A} (d : RelProof Γ p q) :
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
  | orIntroL _ _ => exact le_sup_left
  | orIntroR _ _ => exact le_sup_right
  | orElim _ _ ih₁ ih₂ => exact sup_le ih₁ ih₂
  | implIntro _ ih =>
    rename_i A r p q _
    exact (and_impl_adjunction (r.classifies env) (p.classifies env) (q.classifies env)).mp ih
  | implElim _ ih =>
    rename_i A r p q _
    exact (and_impl_adjunction (r.classifies env) (p.classifies env) (q.classifies env)).mpr ih
  | dne p => exact (negClass_negClass (p.classifies env)).le
  | pullMono m _ ih =>
    rename_i A B p q _
    have h := ((p.classifies env).le_iff (q.classifies env)).mpr ih
    exact ((classifies_pullback (p.classifies env) m.sem_encode).le_iff
      (classifies_pullback (q.classifies env) m.sem_encode)).mp fun x hx => h (m.fn x) hx
  | pullIdL p => exact (pullbackClass_id (p.classifies env)).le
  | pullIdR p => exact (pullbackClass_id (p.classifies env)).ge
  | pullCompL m₁ m₂ p =>
    exact (pullbackClass_comp (p.classifies env) m₁.sem_encode m₂.sem_encode).le
  | pullCompR m₁ m₂ p =>
    exact (pullbackClass_comp (p.classifies env) m₁.sem_encode m₂.sem_encode).ge
  | pullMorEq e p =>
    rename_i A B m₁ m₂
    have h1 := classifies_pullback (p.classifies env) m₁.sem_encode
    have h2 := classifies_pullback (p.classifies env) m₂.sem_encode
    rw [e.sound] at h1
    exact (h1.unique h2).le
  | pullTopR m => exact (pullbackClass_top m.sem_encode).ge
  | pullBotL m =>
    exact ((classifies_pullback (classifies_botClass _) m.sem_encode).le_iff
      (classifies_botClass _)).mp fun _ h => h
  | pullAndL m p q =>
    exact (pullbackClass_and (p.classifies env) (q.classifies env) m.sem_encode).ge
  | pullImplL m p q =>
    exact (pullbackClass_impl (p.classifies env) (q.classifies env) m.sem_encode).ge
  | eqRefl A => exact eqClass_refl A.testable
  | eqSubst p => exact eqClass_leibniz (p.classifies env)
  | eqProd A B =>
    exact (((classifies_pullback (classifies_eqClass A.testable) (RMor.eqProdL A B).sem_encode).and
      (classifies_pullback (classifies_eqClass B.testable) (RMor.eqProdR A B).sem_encode)).le_iff
      (classifies_eqClass (RType.prod A B).testable)).mp fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨h1, h2⟩ =>
      Prod.ext h1 h2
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
    rename_i A' A B
    have hl := classifies_forallFst (T₁ := A'.testable) (T₂ := B.testable)
      (classifies_pullback (p.classifies env) (RMor.prodL m).sem_encode)
    have hr := classifies_pullback (classifies_forallFst (p.classifies env)) m.sem_encode
    exact (hl.unique hr).le
  | beckChevalleyExists m p =>
    rename_i A' A B
    have hl := classifies_pullback (classifies_existsFst (p.classifies env)) m.sem_encode
    have hr := classifies_existsFst (T₁ := A'.testable) (T₂ := B.testable.toTestable)
      (classifies_pullback (p.classifies env) (RMor.prodL m).sem_encode)
    exact (hl.unique hr).le
  | igClosed d r => exact igPred_box_closed (d.classifies env) (r.classifies env)
  | igInduct _ ih =>
    rename_i A d q r _
    exact igPred_box_induct (d.classifies env) (r.classifies env) (q.classifies env) ih

/-! ## Derived syntactic relational & logical rules inside `RelProof` -/

def RelProof.andComm {Γ : RelTheory} {A : RType} (p q : RPred A) :
    RelProof Γ (.and p q) (.and q p) :=
  .andIntro (.andElimR p q) (.andElimL p q)

def RelProof.andMono {Γ : RelTheory} {A : RType} {p₁ p₂ q₁ q₂ : RPred A}
    (d₁ : RelProof Γ p₁ p₂) (d₂ : RelProof Γ q₁ q₂) :
    RelProof Γ (.and p₁ q₁) (.and p₂ q₂) :=
  .andIntro (.trans (.andElimL p₁ q₁) d₁) (.trans (.andElimR p₁ q₁) d₂)

def RelProof.andOrElim {Γ : RelTheory} {A : RType} {r p q s : RPred A}
    (d₁ : RelProof Γ (.and r p) s) (d₂ : RelProof Γ (.and r q) s) :
    RelProof Γ (.and r (.or p q)) s :=
  .trans (.andComm r (.or p q))
    (.implElim (.orElim (.implIntro (.trans (.andComm p r) d₁))
      (.implIntro (.trans (.andComm q r) d₂))))

def RelProof.mp {Γ : RelTheory} {A : RType} (p q : RPred A) :
    RelProof Γ (.and (.impl p q) p) q :=
  .implElim (.refl (.impl p q))

def RelProof.implAntiL {Γ : RelTheory} {A : RType} {p₁ p₂ q : RPred A}
    (d : RelProof Γ p₁ p₂) : RelProof Γ (.impl p₂ q) (.impl p₁ q) :=
  .implIntro (.trans (.andMono (.refl _) d) (.mp p₂ q))

def RelProof.existsUnit {Γ : RelTheory} {A B : RType} (p : RPred (.prod A B)) :
    RelProof Γ p (.pull (.fst A B) (.existsFst p)) :=
  .existsElim (.refl (.existsFst p))

def RelProof.existsMono {Γ : RelTheory} {A B : RType} {p q : RPred (.prod A B)}
    (d : RelProof Γ p q) : RelProof Γ (.existsFst p) (.existsFst q) :=
  .existsIntro (.trans d (.existsUnit q))

def RelProof.forallCounit {Γ : RelTheory} {A B : RType} (p : RPred (.prod A B)) :
    RelProof Γ (.pull (.fst A B) (.forallFst p)) p :=
  .forallElim (.refl (.forallFst p))

/-- Derived syntactic adjunction `relDiamond ⊣ relBox` (intro direction). -/
def RelProof.relDiamondBoxIntro {Γ : RelTheory} {A B : RType}
    {r : RPred (.prod A B)} {p : RPred A} {q : RPred B}
    (d : RelProof Γ (.relDiamond r p) q) : RelProof Γ p (.relBox r q) :=
  -- `existsFst (pull snd p ∧ pull swap r) ≤ q`, so `pull snd p ∧ pull swap r ≤ pull fst q`
  let h1 : RelProof Γ (.and (.pull (.snd B A) p) (.pull (.swap B A) r)) (.pull (.fst B A) q) :=
    .existsElim d
  -- pull along `swap A B`: `pull fst p ∧ r ≤ pull snd q`
  let h2 : RelProof Γ (.pull (.swap A B) (.and (.pull (.snd B A) p) (.pull (.swap B A) r)))
      (.pull (.swap A B) (.pull (.fst B A) q)) := .pullMono (.swap A B) h1
  let hL1 : RelProof Γ (.pull (.fst A B) p) (.pull (.swap A B) (.pull (.snd B A) p)) :=
    .trans (.pullMorEq (.symm (.sndSwap A B)) p) (.pullCompR (.swap A B) (.snd B A) p)
  let hL2 : RelProof Γ r (.pull (.swap A B) (.pull (.swap B A) r)) :=
    .trans (.pullIdR r)
      (.trans (.pullMorEq (.symm (.swapSwap A B)) r) (.pullCompR (.swap A B) (.swap B A) r))
  let hL : RelProof Γ (.and (.pull (.fst A B) p) r)
      (.pull (.swap A B) (.and (.pull (.snd B A) p) (.pull (.swap B A) r))) :=
    .trans (.andMono hL1 hL2) (.pullAndL (.swap A B) _ _)
  let hR : RelProof Γ (.pull (.swap A B) (.pull (.fst B A) q)) (.pull (.snd A B) q) :=
    .trans (.pullCompL (.swap A B) (.fst B A) q) (.pullMorEq (.fstSwap A B) q)
  .forallIntro (.implIntro (.trans hL (.trans h2 hR)))

/-- Derived syntactic adjunction `relDiamond ⊣ relBox` (elim direction). -/
def RelProof.relDiamondBoxElim {Γ : RelTheory} {A B : RType}
    {r : RPred (.prod A B)} {p : RPred A} {q : RPred B}
    (d : RelProof Γ p (.relBox r q)) : RelProof Γ (.relDiamond r p) q :=
  -- `pull fst p ≤ (r ⇒ pull snd q)`, so `pull fst p ∧ r ≤ pull snd q`
  let h1 : RelProof Γ (.and (.pull (.fst A B) p) r) (.pull (.snd A B) q) :=
    .implElim (.forallElim d)
  let h2 : RelProof Γ (.pull (.swap B A) (.and (.pull (.fst A B) p) r))
      (.pull (.swap B A) (.pull (.snd A B) q)) := .pullMono (.swap B A) h1
  let hL1 : RelProof Γ (.pull (.snd B A) p) (.pull (.swap B A) (.pull (.fst A B) p)) :=
    .trans (.pullMorEq (.symm (.fstSwap B A)) p) (.pullCompR (.swap B A) (.fst A B) p)
  let hL : RelProof Γ (.and (.pull (.snd B A) p) (.pull (.swap B A) r))
      (.pull (.swap B A) (.and (.pull (.fst A B) p) r)) :=
    .trans (.andMono hL1 (.refl _)) (.pullAndL (.swap B A) _ _)
  let hR : RelProof Γ (.pull (.swap B A) (.pull (.snd A B) q)) (.pull (.fst B A) q) :=
    .trans (.pullCompL (.swap B A) (.snd A B) q) (.pullMorEq (.sndSwap B A) q)
  .existsIntro (.trans hL (.trans h2 hR))

/-- Derived syntactic totality of every morphism graph: `top ≤ existsFst (graph m)`. -/
def RelProof.graphTotal {Γ : RelTheory} {A B : RType} (m : RMor A B) :
    RelProof Γ (.top A) (.existsFst (.graph m)) :=
  let s : RMor A (.prod A B) := .pair (.id A) m
  -- `(prodL m) ∘ s = diag ∘ m`
  let hEqMor : MorEq (.comp (.diag B) m) (.comp (.prodL m) s) :=
    let h1 : MorEq (.comp (.diag B) m) (.pair m m) :=
      .trans (.pairComp (.id B) (.id B) m) (.pairCongr (.compIdL m) (.compIdL m))
    let h2 : MorEq (.comp (.prodL m) s) (.pair m m) :=
      .trans (.pairComp (.comp m (.fst A B)) (.snd A B) s)
        (.pairCongr
          (.trans (.compAssoc m (.fst A B) s)
            (.trans (.compCongr (.refl m) (.fstPair (.id A) m)) (.compIdR m)))
          (.sndPair (.id A) m))
    .trans h1 (.symm h2)
  let hTopToPullGraph : RelProof Γ (.top A) (.pull s (.graph m)) :=
    .trans (.pullTopR m)
      (.trans (.pullMono m (.eqRefl B))
        (.trans (.pullCompL m (.diag B) (.eq B))
          (.trans (.pullMorEq hEqMor (.eq B)) (.pullCompR s (.prodL m) (.eq B)))))
  let hFstS : MorEq (.comp (.fst A B) s) (.id A) := .fstPair (.id A) m
  .trans hTopToPullGraph
    (.trans (.pullMono s (.existsUnit (.graph m)))
      (.trans (.pullCompL s (.fst A B) (.existsFst (.graph m)))
        (.trans (.pullMorEq hFstS (.existsFst (.graph m))) (.pullIdL _))))

/-! ## Peano induction derived syntactically from first-class `IG` + 2 ground axioms -/

/-- Minimal 2-axiom ground Peano theory on `Nat`:
1. Exhaustion: `top ≤ zero ∨ existsFst predRel` (`∀ m, m = 0 ∨ ∃ n, m = n + 1`).
2. Inductive generation: `top ≤ ig top predRel` (`predRel` generates all of `Nat`). -/
def peanoTheory : RelTheory :=
  [ ⟨.nat, (.top .nat, .or .zero (.existsFst .predRel))⟩
  , ⟨.nat, (.top .nat, .ig (.top .nat) .predRel)⟩
  ]

theorem peanoTheory_models (env : RelEnv) : RelModels env peanoTheory := by
  intro e he
  simp only [peanoTheory, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · rw [← ((RPred.top .nat).classifies env).le_iff
      ((RPred.or .zero (.existsFst .predRel)).classifies env)]
    intro n _
    cases n with
    | zero => exact Or.inl rfl
    | succ k => exact Or.inr ⟨k, rfl⟩
  · rw [← ((RPred.top .nat).classifies env).le_iff
      ((RPred.ig (.top .nat) .predRel).classifies env)]
    intro n _
    exact accIn_iff_acc.mpr ⟨trivial,
      (Subrelation.wf (r := fun i j : ℕ => j = i + 1) (fun h => h.2.2) wf_natPred).apply n⟩

/-- **Derived syntactic Peano induction (NOT a primitive rule!):**
derived purely inside `RelProof` from `igInduct`, `eqSubst`, and the two ground
Peano certificates (`hExh` and `hGen`). -/
def RelProof.natInduct {Γ : RelTheory} {q : RPred .nat}
    (hExh : RelProof Γ (.top .nat) (.or .zero (.existsFst .predRel)))
    (hGen : RelProof Γ (.top .nat) (.ig (.top .nat) .predRel))
    (hBase : RelProof Γ .zero q)
    (hStep : RelProof Γ q (.pull .succ q)) :
    RelProof Γ (.top .nat) q :=
  let B : RPred .nat := .relBoxIn (.top .nat) .predRel q
  let Rmask : RPred (.prod .nat .nat) := .and .predRel (.pull (.snd .nat .nat) (.top .nat))
  -- Case 1: `B ∧ zero ≤ q`
  let hCaseZero : RelProof Γ (.and B .zero) q := .trans (.andElimR B .zero) hBase
  -- Case 2: `B ∧ existsFst predRel ≤ q`
  -- Step 2a: `predRel ∧ pull fst B ≤ pull snd q` via `forallCounit`
  let hToMask : RelProof Γ (.and .predRel (.pull (.fst .nat .nat) B)) Rmask :=
    .andIntro (.andElimL _ _) (.trans (.topIntro _) (.pullTopR (.snd .nat .nat)))
  let hToImpl : RelProof Γ (.and .predRel (.pull (.fst .nat .nat) B))
      (.impl Rmask (.pull (.snd .nat .nat) q)) :=
    .trans (.andElimR _ _) (.forallCounit (.impl Rmask (.pull (.snd .nat .nat) q)))
  let hToSndQ : RelProof Γ (.and .predRel (.pull (.fst .nat .nat) B)) (.pull (.snd .nat .nat) q) :=
    .trans (.andIntro hToImpl hToMask) (.mp Rmask (.pull (.snd .nat .nat) q))
  -- Step 2b: `pull snd q ≤ pull (prodR succ) (pull snd q)` via `hStep` + `snd ∘ prodR succ = succ ∘ snd`
  let hSndStep : RelProof Γ (.pull (.snd .nat .nat) q)
      (.pull (.prodR .succ) (.pull (.snd .nat .nat) q)) :=
    .trans (.pullMono (.snd .nat .nat) hStep)
      (.trans (.pullCompL (.snd .nat .nat) .succ q)
        (.trans (.pullMorEq (.symm (.sndProdR .succ)) q)
          (.pullCompR (.prodR .succ) (.snd .nat .nat) q)))
  -- Step 2c: `predRel ∧ pull (prodR succ) (pull snd q) ≤ pull fst q` via `eqSubst`
  let hCong : RelProof Γ (.and .predRel (.pull (.prodR .succ) (.pull (.snd .nat .nat) q)))
      (.pull (.fst .nat .nat) q) :=
    .trans (.pullAndL (.prodR .succ) (.eq .nat) (.pull (.snd .nat .nat) q))
      (.trans (.pullMono (.prodR .succ) (.eqSubst q))
        (.trans (.pullCompL (.prodR .succ) (.fst .nat .nat) q)
          (.pullMorEq (.fstProdR .succ) q)))
  let hPredStep : RelProof Γ (.and .predRel (.pull (.fst .nat .nat) B)) (.pull (.fst .nat .nat) q) :=
    .trans (.andIntro (.andElimL _ _) (.trans hToSndQ hSndStep)) hCong
  let hCaseEx : RelProof Γ (.and B (.existsFst .predRel)) q :=
    .trans (.andComm B (.existsFst .predRel))
      (.implElim (.existsIntro
        (.trans (.implIntro hPredStep) (.pullImplL (.fst .nat .nat) B q))))
  -- Combine cases using `hExh`: `B ≤ q`
  let hB_le_Q : RelProof Γ B q :=
    .trans (.andIntro (.refl B) (.trans (.topIntro B) hExh))
      (.andOrElim hCaseZero hCaseEx)
  .trans hGen (.igInduct (.trans (.andElimR (.top .nat) B) hB_le_Q))

/-- **Derived syntactic second-coordinate Peano induction on `A × Nat` for arbitrary parameter `A`:**
derived purely from `RelProof.natInduct`, `swap`, and `beckChevalleyForall`. -/
def RelProof.natParamSndInduct {Γ : RelTheory} {A : RType} {q : RPred (.prod A .nat)}
    (hExh : RelProof Γ (.top .nat) (.or .zero (.existsFst .predRel)))
    (hGen : RelProof Γ (.top .nat) (.ig (.top .nat) .predRel))
    (hBase : RelProof Γ (.pull (.snd A .nat) .zero) q)
    (hStep : RelProof Γ q (.pull (.prodR .succ) q)) :
    RelProof Γ (.top (.prod A .nat)) q :=
  let sw := RMor.swap .nat A
  let sw' := RMor.swap A .nat
  let qs : RPred (.prod .nat A) := .pull sw q
  let allM : RPred .nat := .forallFst qs
  -- Base: `zero ≤ allM`
  let hBaseAll : RelProof Γ .zero allM :=
    .forallIntro
      (.trans (.pullMorEq (.symm (.sndSwap .nat A)) .zero)
        (.trans (.pullCompR sw (.snd A .nat) .zero) (.pullMono sw hBase)))
  -- Step: `allM ≤ pull succ allM`
  let hStepQs : RelProof Γ qs (.pull (.prodL .succ) qs) :=
    .trans (.pullMono sw hStep)
      (.trans (.pullCompL sw (.prodR .succ) q)
        (.trans (.pullMorEq (.prodRSwap .succ) q) (.pullCompR (.prodL .succ) sw q)))
  let hStepAll : RelProof Γ allM (.pull .succ allM) :=
    .trans (.forallIntro (.trans (.forallCounit qs) hStepQs))
      (.beckChevalleyForall .succ qs)
  -- Conclude `top ≤ allM`, then unfold `∀` and `swap ∘ swap = id`
  let hTopAll : RelProof Γ (.top .nat) allM :=
    .natInduct hExh hGen hBaseAll hStepAll
  let hTopQs : RelProof Γ (.top (.prod .nat A)) qs :=
    .trans (.pullTopR (.fst .nat A)) (.forallElim hTopAll)
  .trans (.pullTopR sw')
    (.trans (.pullMono sw' hTopQs)
      (.trans (.pullCompL sw' sw q)
        (.trans (.pullMorEq (.swapSwap A .nat) q) (.pullIdL q))))

/-- **Derived syntactic second-coordinate Peano induction on `Nat × Nat`:**
specialization of `RelProof.natParamSndInduct` to `A = .nat`. -/
def RelProof.natProdSndInduct {Γ : RelTheory} {q : RPred (.prod .nat .nat)}
    (hExh : RelProof Γ (.top .nat) (.or .zero (.existsFst .predRel)))
    (hGen : RelProof Γ (.top .nat) (.ig (.top .nat) .predRel))
    (hBase : RelProof Γ (.pull (.snd .nat .nat) .zero) q)
    (hStep : RelProof Γ q (.pull (.prodR .succ) q)) :
    RelProof Γ (.top (.prod .nat .nat)) q :=
  .natParamSndInduct hExh hGen hBase hStep

/-- **Derived syntactic nested lexicographic induction schema on `Nat × Nat`:**
derived purely from first-class `igInduct` + `peanoTheory` + Cartesian hyperdoctrine laws. -/
def RelProof.natLexInduct {Γ : RelTheory} (q : RPred (.prod .nat .nat))
    (hExh : RelProof Γ (.top .nat) (.or .zero (.existsFst .predRel)))
    (hGen : RelProof Γ (.top .nat) (.ig (.top .nat) .predRel))
    (hZeroRow : RelProof Γ (.pull (.fst .nat .nat) .zero) q)
    (hStepZero : RelProof Γ
      (.and (.pull (.snd .nat .nat) .zero) (.pull (.fst .nat .nat) (.forallFst q)))
      (.pull (.prodL .succ) q))
    (hStepSucc : RelProof Γ
      (.and (.pull (.fst .nat .nat) (.forallFst q)) (.pull (.prodL .succ) q))
      (.pull (.prodR .succ) (.pull (.prodL .succ) q))) :
    RelProof Γ (.top (.prod .nat .nat)) q :=
  let r := RPred.pull (.prodL .succ) q
  let allQ := RPred.forallFst q
  let u := RPred.pull (.fst .nat .nat) allQ
  let z₂ := RPred.pull (.snd .nat .nat) .zero
  let w := RPred.impl u r
  let hOuterBase : RelProof Γ .zero allQ := .forallIntro hZeroRow
  let hInnerBase : RelProof Γ z₂ w := .implIntro hStepZero
  let hWU_le_UR : RelProof Γ (.and w u) (.and u r) := .andIntro (.andElimR w u) (.mp u r)
  let hW_le_implU_stepR : RelProof Γ w (.impl u (.pull (.prodR .succ) r)) :=
    .implIntro (.trans hWU_le_UR hStepSucc)
  let hStepSndU_le_U : RelProof Γ (.pull (.prodR .succ) u) u :=
    .trans (.pullCompL (.prodR .succ) (.fst .nat .nat) allQ)
      (.pullMorEq (.fstProdR .succ) allQ)
  let hInnerStep : RelProof Γ w (.pull (.prodR .succ) w) :=
    .trans hW_le_implU_stepR
      (.trans (.implAntiL hStepSndU_le_U) (.pullImplL (.prodR .succ) u r))
  let hTop_le_W : RelProof Γ (.top (.prod .nat .nat)) w :=
    .natProdSndInduct hExh hGen hInnerBase hInnerStep
  let hU_le_R : RelProof Γ u r :=
    .trans (.andIntro (.topIntro u) (.refl u)) (.implElim hTop_le_W)
  let hOuterStep : RelProof Γ allQ (.pull .succ allQ) :=
    .trans (.forallIntro hU_le_R) (.beckChevalleyForall .succ q)
  let hTopNat_le_All : RelProof Γ (.top .nat) allQ :=
    .natInduct hExh hGen hOuterBase hOuterStep
  .trans (.pullTopR (.fst .nat .nat)) (.forallElim hTopNat_le_All)

end Hstar.Observation.Completion.RelHorn
