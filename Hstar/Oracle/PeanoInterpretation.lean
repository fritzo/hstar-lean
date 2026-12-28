module

public import Hstar.Oracle.RelationalHorn

/-! # Interpretation of first-order Peano Arithmetic (PA) inside `RelProof`

Establishes a formally verified proof-theoretic lower bound for the first-class
relational Horn calculus `RelProof`: an arbitrary derivation in standard
classical first-order Peano Arithmetic (`PADeriv φ`, with arbitrary parameters
in induction) translates into a syntactic derivation
`RelProof paTheory (.top (natVec n)) (translateForm φ)` with exact semantic
faithfulness in `Hstar.Observation.Completion`.

## Minimal calculus extension and axiom accounting

- **Extensions to `RelationalHorn.lean`:** zero new `RType`, `RMor`, or `RPred`
  constructors; only two 0-premise hyperdoctrine rules added to `RelProof`:
  `pullBotL` (pullback preserves `⊥`) and `eqProd` (componentwise pair equality,
  completing Lawvere equality with parameters).
- **Ground certificates in `paTheory` (14 sequents):**
  - 2 Peano structural certificates (`peanoTheory`: exhaustion and `ig` generation).
  - 2 zero-constant certificates (`zero(0)` and `zero(n) → n = 0`).
  - 2 successor constructor certificates (`succ(n) ≠ 0`, `succ(m) = succ(n) → m = n`).
  - 8 defining recursive equations (4 biconditionals) for `addRel` and `mulRel`.
- **Derived internally inside `RelProof paTheory` (zero axioms):**
  - Parameterized Peano induction (`RelProof.natParamSndInduct`, derived from `igInduct`).
  - Totality and functionality of `addRel`, `mulRel`, and all `PATerm`s (`addRelIsFun`,
    `mulRelIsFun`, `translateTermIsFun`).
  - Full Lawvere equality with parameters (`eqSubstOn`, symmetry, transitivity, congruence).
  - Full parallel relational substitution (`translateFormSubst`).
  - Complete Hilbert-style classical first-order Peano Arithmetic (`interpretPA`).
-/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion.Peano

open Hstar.Observation.Completion
open Hstar.Observation.Completion.RelHorn

/-! ## Section 1: Certified `MorEq` normalizer for concrete types + polymorphic helpers -/

/-- Atomic projection path from a concrete `RType` to `.nat`. -/
def NatAtom : RType → Type
  | .nat => Unit
  | .prod A B => NatAtom A ⊕ NatAtom B

def NatAtom.toMor : {A : RType} → NatAtom A → RMor A .nat
  | .nat, () => .id .nat
  | .prod A B, .inl a => .comp a.toMor (.fst A B)
  | .prod A B, .inr b => .comp b.toMor (.snd A B)

/-- Normal form for a morphism `RMor A .nat`. -/
inductive NatExpr (A : RType) where
  | const (k s : ℕ) : NatExpr A
  | atom (a : NatAtom A) (s : ℕ) : NatExpr A

def applySucc {A : RType} : ℕ → RMor A .nat → RMor A .nat
  | 0, f => f
  | s + 1, f => .comp .succ (applySucc s f)

def NatExpr.toMor {A : RType} : NatExpr A → RMor A .nat
  | .const k s => applySucc s (.constNat A k)
  | .atom a s => applySucc s a.toMor

def NatExpr.addSucc {A : RType} (t : ℕ) : NatExpr A → NatExpr A
  | .const k s => .const k (s + t)
  | .atom a s => .atom a (s + t)

/-- Normal form for a morphism `RMor A B`. -/
def NormMor (A : RType) : RType → Type
  | .nat => NatExpr A
  | .prod B C => NormMor A B × NormMor A C

def NormMor.toMor {A : RType} : {B : RType} → NormMor A B → RMor A B
  | .nat, e => NatExpr.toMor e
  | .prod _ _, (f, g) => .pair f.toMor g.toMor

def NatExpr.mapAtom {A B : RType} (h : NatAtom B → NatAtom A) : NatExpr B → NatExpr A
  | .const k s => .const k s
  | .atom a s => .atom (h a) s

def NormMor.mapAtom {A B : RType} (h : NatAtom B → NatAtom A) :
    {C : RType} → NormMor B C → NormMor A C
  | .nat, e => NatExpr.mapAtom h e
  | .prod _ _, (f, g) => (f.mapAtom h, g.mapAtom h)

def normId : (A : RType) → NormMor A A
  | .nat => .atom () 0
  | .prod A B => ((normId A).mapAtom Sum.inl, (normId B).mapAtom Sum.inr)

def evalAtom {A : RType} : {B : RType} → NatAtom B → NormMor A B → NatExpr A
  | .nat, (), e => e
  | .prod _ _, .inl a, (f, _) => evalAtom a f
  | .prod _ _, .inr b, (_, g) => evalAtom b g

def NormMor.comp {A B : RType} : {C : RType} → NormMor B C → NormMor A B → NormMor A C
  | .nat, .const k s, _ => .const k s
  | .nat, .atom a s, f => (evalAtom a f).addSucc s
  | .prod _ _, (g₁, g₂), f => (g₁.comp f, g₂.comp f)

def _root_.Hstar.Observation.Completion.RelHorn.RMor.norm : {A B : RType} → RMor A B → NormMor A B
  | A, _, .id _ => normId A
  | _, _, .comp g f => g.norm.comp f.norm
  | _, _, .fst A B => (normId (.prod A B)).1
  | _, _, .snd A B => (normId (.prod A B)).2
  | _, _, .pair f g => (f.norm, g.norm)
  | _, _, .constNat _ k => .const k 0
  | _, _, .succ => .atom () 1

def applySuccComp {A B : RType} (s : ℕ) (g : RMor B .nat) (f : RMor A B) :
    MorEq (.comp (applySucc s g) f) (applySucc s (.comp g f)) := by
  induction s with
  | zero => exact .refl _
  | succ s ih => exact .trans (.compAssoc .succ _ f) (.compCongr (.refl .succ) ih)

def applySuccAdd {A : RType} (t s : ℕ) (f : RMor A .nat) :
    MorEq (applySucc t (applySucc s f)) (applySucc (s + t) f) := by
  induction t with
  | zero => exact .refl _
  | succ t ih => exact .compCongr (.refl .succ) ih

def applySuccCongr {A : RType} (s : ℕ) {f g : RMor A .nat} (h : MorEq f g) :
    MorEq (applySucc s f) (applySucc s g) := by
  induction s with
  | zero => exact h
  | succ s ih => exact .compCongr (.refl .succ) ih

def evalAtomEq {A : RType} : {B : RType} → (a : NatAtom B) → (f : NormMor A B) →
    MorEq (.comp a.toMor f.toMor) (evalAtom a f).toMor
  | .nat, (), e => .compIdL (NatExpr.toMor e)
  | .prod B C, .inl a, (f, g) =>
    .trans (.compAssoc a.toMor (.fst B C) (.pair f.toMor g.toMor))
      (.trans (.compCongr (.refl a.toMor) (.fstPair f.toMor g.toMor)) (evalAtomEq a f))
  | .prod B C, .inr b, (f, g) =>
    .trans (.compAssoc b.toMor (.snd B C) (.pair f.toMor g.toMor))
      (.trans (.compCongr (.refl b.toMor) (.sndPair f.toMor g.toMor)) (evalAtomEq b g))

def normCompEq {A B : RType} : {C : RType} → (g : NormMor B C) → (f : NormMor A B) →
    MorEq (.comp g.toMor f.toMor) (g.comp f).toMor
  | .nat, .const k s, f =>
    .trans (applySuccComp s (.constNat B k) f.toMor) (applySuccCongr s (.constComp k f.toMor))
  | .nat, .atom a s, f => by
    change MorEq (.comp (applySucc s a.toMor) f.toMor) ((evalAtom a f).addSucc s).toMor
    have h := evalAtomEq a f
    cases he : evalAtom a f with
    | const k t =>
      rw [he] at h
      exact .trans (applySuccComp s a.toMor f.toMor)
        (.trans (applySuccCongr s h) (applySuccAdd s t (.constNat A k)))
    | atom a' t =>
      rw [he] at h
      exact .trans (applySuccComp s a.toMor f.toMor)
        (.trans (applySuccCongr s h) (applySuccAdd s t a'.toMor))
  | .prod _ _, (g₁, g₂), f =>
    .trans (.pairComp g₁.toMor g₂.toMor f.toMor) (.pairCongr (normCompEq g₁ f) (normCompEq g₂ f))

def mapAtomInlEq {A B : RType} : {C : RType} → (f : NormMor A C) →
    MorEq (.comp f.toMor (.fst A B)) (f.mapAtom Sum.inl).toMor
  | .nat, .const k s =>
    .trans (applySuccComp s (.constNat A k) (.fst A B)) (applySuccCongr s (.constComp k (.fst A B)))
  | .nat, .atom a s => applySuccComp s a.toMor (.fst A B)
  | .prod _ _, (f₁, f₂) =>
    .trans (.pairComp f₁.toMor f₂.toMor (.fst A B))
      (.pairCongr (mapAtomInlEq f₁) (mapAtomInlEq f₂))

def mapAtomInrEq {A B : RType} : {C : RType} → (f : NormMor B C) →
    MorEq (.comp f.toMor (.snd A B)) (f.mapAtom Sum.inr).toMor
  | .nat, .const k s =>
    .trans (applySuccComp s (.constNat B k) (.snd A B)) (applySuccCongr s (.constComp k (.snd A B)))
  | .nat, .atom a s => applySuccComp s a.toMor (.snd A B)
  | .prod _ _, (f₁, f₂) =>
    .trans (.pairComp f₁.toMor f₂.toMor (.snd A B))
      (.pairCongr (mapAtomInrEq f₁) (mapAtomInrEq f₂))

def normIdEq : (A : RType) → MorEq (.id A) (normId A).toMor
  | .nat => .refl (.id .nat)
  | .prod A B =>
    let h1 : MorEq (.fst A B) ((normId A).mapAtom Sum.inl).toMor :=
      .trans (.symm (.compIdL (.fst A B)))
        (.trans (.compCongr (normIdEq A) (.refl (.fst A B))) (mapAtomInlEq (normId A)))
    let h2 : MorEq (.snd A B) ((normId B).mapAtom Sum.inr).toMor :=
      .trans (.symm (.compIdL (.snd A B)))
        (.trans (.compCongr (normIdEq B) (.refl (.snd A B))) (mapAtomInrEq (normId B)))
    .trans (.symm (.pairEta A B)) (.pairCongr h1 h2)

/-- Every morphism is `MorEq`-equal to its normal form. -/
def _root_.Hstar.Observation.Completion.RelHorn.RMor.normEq :
    {A B : RType} → (f : RMor A B) → MorEq f f.norm.toMor
  | A, _, .id _ => normIdEq A
  | _, _, .comp g f =>
    .trans (.compCongr g.normEq f.normEq) (normCompEq g.norm f.norm)
  | _, _, .fst A B =>
    .trans (.symm (.compIdL (.fst A B)))
      (.trans (.compCongr (normIdEq A) (.refl (.fst A B))) (mapAtomInlEq (normId A)))
  | _, _, .snd A B =>
    .trans (.symm (.compIdL (.snd A B)))
      (.trans (.compCongr (normIdEq B) (.refl (.snd A B))) (mapAtomInrEq (normId B)))
  | _, _, .pair f g => .pairCongr f.normEq g.normEq
  | _, _, .constNat _ _ => .refl _
  | _, _, .succ => .symm (.compIdR .succ)

/-- Certified `MorEq` by normalization: for any concrete `f, g` with `f.norm = g.norm`,
`morEq rfl` produces a full syntactic `MorEq f g` proof term. -/
def morEq {A B : RType} {f g : RMor A B} (h : f.norm = g.norm) : MorEq f g :=
  .trans f.normEq (h ▸ g.normEq.symm)

/-! ### Polymorphic `MorEq` helpers for generic `RType` variables -/

def _root_.Hstar.Observation.Completion.RelHorn.MorEq.prodLId (A B : RType) :
    MorEq (.prodL (.id A) (B := B)) (.id (.prod A B)) :=
  .trans (.pairCongr (.compIdL (.fst A B)) (.refl (.snd A B))) (.pairEta A B)

def _root_.Hstar.Observation.Completion.RelHorn.MorEq.prodLComp {A'' A' A B : RType}
    (g : RMor A' A) (f : RMor A'' A') :
    MorEq (.comp (.prodL (B := B) g) (.prodL f)) (.prodL (.comp g f)) :=
  .trans (.pairComp (.comp g (.fst A' B)) (.snd A' B) (.prodL f))
    (.pairCongr
      (.trans (.compAssoc g (.fst A' B) (.prodL f))
        (.trans (.compCongr (.refl g) (.fstProdL f)) (.symm (.compAssoc g f (.fst A'' B)))))
      (.sndProdL f))

def _root_.Hstar.Observation.Completion.RelHorn.MorEq.prodLPair {A' A B : RType}
    (f : RMor A' A) (g : RMor A' B) {C : RType} (h : RMor A C) :
    MorEq (.comp (.prodL h) (.pair f g)) (.pair (.comp h f) g) :=
  .trans (.pairComp (.comp h (.fst A B)) (.snd A B) (.pair f g))
    (.pairCongr
      (.trans (.compAssoc h (.fst A B) (.pair f g)) (.compCongr (.refl h) (.fstPair f g)))
      (.sndPair f g))

def _root_.Hstar.Observation.Completion.RelHorn.RMor.swapLast (A B C : RType) :
    RMor (.prod (.prod A C) B) (.prod (.prod A B) C) :=
  .pair (.pair (.comp (.fst A C) (.fst (.prod A C) B)) (.snd (.prod A C) B))
    (.comp (.snd A C) (.fst (.prod A C) B))

def _root_.Hstar.Observation.Completion.RelHorn.MorEq.swapLastInv (A B C : RType) :
    MorEq (.comp (.swapLast A C B) (.swapLast A B C)) (.id (.prod (.prod A C) B)) := by
  let sl := RMor.swapLast A B C
  have h1 : MorEq (.comp (.fst (.prod A B) C) sl)
      (.pair (.comp (.fst A C) (.fst (.prod A C) B)) (.snd (.prod A C) B)) :=
    .fstPair _ _
  have h2 : MorEq (.comp (.snd (.prod A B) C) sl) (.comp (.snd A C) (.fst (.prod A C) B)) :=
    .sndPair _ _
  have hA : MorEq (.comp (.fst A B) (.comp (.fst (.prod A B) C) sl))
      (.comp (.fst A C) (.fst (.prod A C) B)) :=
    .trans (.compCongr (.refl _) h1) (.fstPair _ _)
  have hB : MorEq (.comp (.snd A B) (.comp (.fst (.prod A B) C) sl)) (.snd (.prod A C) B) :=
    .trans (.compCongr (.refl _) h1) (.sndPair _ _)
  have hL : MorEq (.comp (.pair (.comp (.fst A B) (.fst (.prod A B) C)) (.snd (.prod A B) C)) sl)
      (.fst (.prod A C) B) :=
    .trans (.pairComp _ _ sl)
      (.trans (.pairCongr (.trans (.compAssoc _ _ _) hA) h2)
        (.trans (.symm (.pairComp (.fst A C) (.snd A C) (.fst (.prod A C) B)))
          (.trans (.compCongr (.pairEta A C) (.refl _)) (.compIdL _))))
  exact .trans (.pairComp _ _ sl)
    (.trans (.pairCongr hL (.trans (.compAssoc _ _ _) hB)) (.pairEta (.prod A C) B))

def _root_.Hstar.Observation.Completion.RelHorn.RMor.assocR (A B C : RType) :
    RMor (.prod (.prod A B) C) (.prod A (.prod B C)) :=
  .pair (.comp (.fst A B) (.fst (.prod A B) C))
    (.pair (.comp (.snd A B) (.fst (.prod A B) C)) (.snd (.prod A B) C))

def _root_.Hstar.Observation.Completion.RelHorn.RMor.assocL (A B C : RType) :
    RMor (.prod A (.prod B C)) (.prod (.prod A B) C) :=
  .pair (.pair (.fst A (.prod B C)) (.comp (.fst B C) (.snd A (.prod B C))))
    (.comp (.snd B C) (.snd A (.prod B C)))

def _root_.Hstar.Observation.Completion.RelHorn.MorEq.assocLR (A B C : RType) :
    MorEq (.comp (.assocL A B C) (.assocR A B C)) (.id (.prod (.prod A B) C)) := by
  let r := RMor.assocR A B C
  have h1 : MorEq (.comp (.fst A (.prod B C)) r) (.comp (.fst A B) (.fst (.prod A B) C)) :=
    .fstPair _ _
  have h2 : MorEq (.comp (.snd A (.prod B C)) r)
      (.pair (.comp (.snd A B) (.fst (.prod A B) C)) (.snd (.prod A B) C)) :=
    .sndPair _ _
  have hB : MorEq (.comp (.fst B C) (.comp (.snd A (.prod B C)) r))
      (.comp (.snd A B) (.fst (.prod A B) C)) :=
    .trans (.compCongr (.refl _) h2) (.fstPair _ _)
  have hC : MorEq (.comp (.snd B C) (.comp (.snd A (.prod B C)) r)) (.snd (.prod A B) C) :=
    .trans (.compCongr (.refl _) h2) (.sndPair _ _)
  have hL : MorEq (.comp (.pair (.fst A (.prod B C)) (.comp (.fst B C) (.snd A (.prod B C)))) r)
      (.fst (.prod A B) C) :=
    .trans (.pairComp _ _ r)
      (.trans (.pairCongr h1 (.trans (.compAssoc _ _ _) hB))
        (.trans (.symm (.pairComp (.fst A B) (.snd A B) (.fst (.prod A B) C)))
          (.trans (.compCongr (.pairEta A B) (.refl _)) (.compIdL _))))
  exact .trans (.pairComp _ _ r)
    (.trans (.pairCongr hL (.trans (.compAssoc _ _ _) hC)) (.pairEta (.prod A B) C))

def _root_.Hstar.Observation.Completion.RelHorn.MorEq.assocRL (A B C : RType) :
    MorEq (.comp (.assocR A B C) (.assocL A B C)) (.id (.prod A (.prod B C))) := by
  let l := RMor.assocL A B C
  have h1 : MorEq (.comp (.fst (.prod A B) C) l)
      (.pair (.fst A (.prod B C)) (.comp (.fst B C) (.snd A (.prod B C)))) :=
    .fstPair _ _
  have h2 : MorEq (.comp (.snd (.prod A B) C) l) (.comp (.snd B C) (.snd A (.prod B C))) :=
    .sndPair _ _
  have hA : MorEq (.comp (.fst A B) (.comp (.fst (.prod A B) C) l)) (.fst A (.prod B C)) :=
    .trans (.compCongr (.refl _) h1) (.fstPair _ _)
  have hB : MorEq (.comp (.snd A B) (.comp (.fst (.prod A B) C) l))
      (.comp (.fst B C) (.snd A (.prod B C))) :=
    .trans (.compCongr (.refl _) h1) (.sndPair _ _)
  have hR : MorEq (.comp (.pair (.comp (.snd A B) (.fst (.prod A B) C)) (.snd (.prod A B) C)) l)
      (.snd A (.prod B C)) :=
    .trans (.pairComp _ _ l)
      (.trans (.pairCongr (.trans (.compAssoc _ _ _) hB) h2)
        (.trans (.symm (.pairComp (.fst B C) (.snd B C) (.snd A (.prod B C))))
          (.trans (.compCongr (.pairEta B C) (.refl _)) (.compIdL _))))
  exact .trans (.pairComp _ _ l)
    (.trans (.pairCongr (.trans (.compAssoc _ _ _) hA) hR) (.pairEta A (.prod B C)))

/-! ## Section 2: Hyperdoctrine toolkit inside `RelProof` -/

/-- Bidirectional syntactic provable equivalence inside `RelProof Γ`. -/
structure RelEquiv (Γ : RelTheory) {A : RType} (p q : RPred A) where
  mp : RelProof Γ p q
  mpr : RelProof Γ q p

def RelEquiv.refl {Γ : RelTheory} {A : RType} (p : RPred A) : RelEquiv Γ p p :=
  ⟨.refl p, .refl p⟩

def RelEquiv.symm {Γ : RelTheory} {A : RType} {p q : RPred A} (e : RelEquiv Γ p q) :
    RelEquiv Γ q p :=
  ⟨e.mpr, e.mp⟩

def RelEquiv.trans {Γ : RelTheory} {A : RType} {p q r : RPred A}
    (e₁ : RelEquiv Γ p q) (e₂ : RelEquiv Γ q r) : RelEquiv Γ p r :=
  ⟨.trans e₁.mp e₂.mp, .trans e₂.mpr e₁.mpr⟩

def _root_.Hstar.Observation.Completion.RelHorn.RelProof.implMono {Γ : RelTheory} {A : RType}
    {p₁ p₂ q₁ q₂ : RPred A} (dp : RelProof Γ p₂ p₁) (dq : RelProof Γ q₁ q₂) :
    RelProof Γ (.impl p₁ q₁) (.impl p₂ q₂) :=
  .implIntro (.trans (.andMono (.refl _) dp) (.trans (.mp p₁ q₁) dq))

def _root_.Hstar.Observation.Completion.RelHorn.RelProof.forallMono {Γ : RelTheory} {A B : RType}
    {p q : RPred (.prod A B)} (d : RelProof Γ p q) : RelProof Γ (.forallFst p) (.forallFst q) :=
  .forallIntro (.trans (.forallCounit p) d)

def RelEquiv.andCongr {Γ : RelTheory} {A : RType} {p₁ p₂ q₁ q₂ : RPred A}
    (ep : RelEquiv Γ p₁ p₂) (eq : RelEquiv Γ q₁ q₂) :
    RelEquiv Γ (.and p₁ q₁) (.and p₂ q₂) :=
  ⟨.andMono ep.mp eq.mp, .andMono ep.mpr eq.mpr⟩

def RelEquiv.implCongr {Γ : RelTheory} {A : RType} {p₁ p₂ q₁ q₂ : RPred A}
    (ep : RelEquiv Γ p₁ p₂) (eq : RelEquiv Γ q₁ q₂) :
    RelEquiv Γ (.impl p₁ q₁) (.impl p₂ q₂) :=
  ⟨.implMono ep.mpr eq.mp, .implMono ep.mp eq.mpr⟩

def RelEquiv.pullCongr {Γ : RelTheory} {A B : RType} (m : RMor A B) {p q : RPred B}
    (e : RelEquiv Γ p q) : RelEquiv Γ (.pull m p) (.pull m q) :=
  ⟨.pullMono m e.mp, .pullMono m e.mpr⟩

def RelEquiv.existsCongr {Γ : RelTheory} {A B : RType} {p q : RPred (.prod A B)}
    (e : RelEquiv Γ p q) : RelEquiv Γ (.existsFst p) (.existsFst q) :=
  ⟨.existsMono e.mp, .existsMono e.mpr⟩

def RelEquiv.forallCongr {Γ : RelTheory} {A B : RType} {p q : RPred (.prod A B)}
    (e : RelEquiv Γ p q) : RelEquiv Γ (.forallFst p) (.forallFst q) :=
  ⟨.forallMono e.mp, .forallMono e.mpr⟩

def _root_.Hstar.Observation.Completion.RelHorn.RelProof.pullAndR {Γ : RelTheory} {A B : RType}
    (m : RMor A B) (p q : RPred B) :
    RelProof Γ (.pull m (.and p q)) (.and (.pull m p) (.pull m q)) :=
  .andIntro (.pullMono m (.andElimL p q)) (.pullMono m (.andElimR p q))

def _root_.Hstar.Observation.Completion.RelHorn.RelProof.pullImplR {Γ : RelTheory} {A B : RType}
    (m : RMor A B) (p q : RPred B) :
    RelProof Γ (.pull m (.impl p q)) (.impl (.pull m p) (.pull m q)) :=
  .implIntro (.trans (.pullAndL m (.impl p q) p) (.pullMono m (.mp p q)))

def _root_.Hstar.Observation.Completion.RelHorn.RelProof.beckChevalleyForallR {Γ : RelTheory}
    {A' A B : RType} (m : RMor A' A) (p : RPred (.prod A B)) :
    RelProof Γ (.pull m (.forallFst p)) (.forallFst (.pull (.prodL m) p)) :=
  .forallIntro
    (.trans (.pullCompL (.fst A' B) m (.forallFst p))
      (.trans (.pullMorEq (.symm (.fstProdL m)) (.forallFst p))
        (.trans (.pullCompR (.prodL m) (.fst A B) (.forallFst p))
          (.pullMono (.prodL m) (.forallCounit p)))))

def _root_.Hstar.Observation.Completion.RelHorn.RelProof.beckChevalleyExistsL {Γ : RelTheory}
    {A' A B : RType} (m : RMor A' A) (p : RPred (.prod A B)) :
    RelProof Γ (.existsFst (.pull (.prodL m) p)) (.pull m (.existsFst p)) :=
  .existsIntro
    (.trans (.pullMono (.prodL m) (.existsUnit p))
      (.trans (.pullCompL (.prodL m) (.fst A B) (.existsFst p))
        (.trans (.pullMorEq (.fstProdL m) (.existsFst p))
          (.pullCompR (.fst A' B) m (.existsFst p)))))

def pullIdEquiv {Γ : RelTheory} {A : RType} (p : RPred A) :
    RelEquiv Γ (.pull (.id A) p) p :=
  ⟨.pullIdL p, .pullIdR p⟩

def pullCompEquiv {Γ : RelTheory} {A B C : RType} (m₁ : RMor A B) (m₂ : RMor B C) (p : RPred C) :
    RelEquiv Γ (.pull m₁ (.pull m₂ p)) (.pull (.comp m₂ m₁) p) :=
  ⟨.pullCompL m₁ m₂ p, .pullCompR m₁ m₂ p⟩

def pullMorEqEquiv {Γ : RelTheory} {A B : RType} {m₁ m₂ : RMor A B} (e : MorEq m₁ m₂) (p : RPred B) :
    RelEquiv Γ (.pull m₁ p) (.pull m₂ p) :=
  ⟨.pullMorEq e p, .pullMorEq e.symm p⟩

/-- Frobenius reciprocity for `∃`: `(∃b. p(a, b)) ∧ q(a) ↔ ∃b. p(a, b) ∧ q(a)`. -/
def existsAndL {Γ : RelTheory} {A B : RType} (p : RPred (.prod A B)) (q : RPred A) :
    RelEquiv Γ (.and (.existsFst p) q) (.existsFst (.and p (.pull (.fst A B) q))) where
  mp :=
    .implElim (.existsIntro
      (.trans (.implIntro (.existsUnit (.and p (.pull (.fst A B) q))))
        (.pullImplL (.fst A B) q (.existsFst (.and p (.pull (.fst A B) q))))))
  mpr :=
    .existsIntro
      (.trans (.andMono (.existsUnit p) (.refl _))
        (.pullAndL (.fst A B) (.existsFst p) q))

def existsAndR {Γ : RelTheory} {A B : RType} (q : RPred A) (p : RPred (.prod A B)) :
    RelEquiv Γ (.and q (.existsFst p)) (.existsFst (.and (.pull (.fst A B) q) p)) :=
  ⟨.trans (.andComm q (.existsFst p))
     (.trans (existsAndL p q).mp (.existsMono (.andComm p (.pull (.fst A B) q)))),
   .trans (.existsMono (.andComm (.pull (.fst A B) q) p))
     (.trans (existsAndL p q).mpr (.andComm (.existsFst p) q))⟩

/-- Existential witness introduction at a morphism `m : A → B`. -/
def _root_.Hstar.Observation.Completion.RelHorn.RelProof.existsLift {Γ : RelTheory} {A B : RType}
    (m : RMor A B) (p : RPred (.prod A B)) :
    RelProof Γ (.pull (.pair (.id A) m) p) (.existsFst p) :=
  .trans (.pullMono (.pair (.id A) m) (.existsUnit p))
    (.trans (.pullCompL (.pair (.id A) m) (.fst A B) (.existsFst p))
      (.trans (.pullMorEq (.fstPair (.id A) m) (.existsFst p)) (.pullIdL _)))

/-- Universal instantiation at a morphism `m : A → B`. -/
def _root_.Hstar.Observation.Completion.RelHorn.RelProof.forallInst {Γ : RelTheory} {A B : RType}
    (m : RMor A B) (p : RPred (.prod A B)) :
    RelProof Γ (.forallFst p) (.pull (.pair (.id A) m) p) :=
  .trans (.pullIdR (.forallFst p))
    (.trans (.pullMorEq (.symm (.fstPair (.id A) m)) (.forallFst p))
      (.trans (.pullCompR (.pair (.id A) m) (.fst A B) (.forallFst p))
        (.pullMono (.pair (.id A) m) (.forallCounit p))))

/-- Swapping two nested existential quantifiers `∃b ∃c. p((a, b), c) ↔ ∃c ∃b. p((a, b), c)`. -/
def existsSwap {Γ : RelTheory} {A B C : RType} (p : RPred (.prod (.prod A B) C)) :
    RelEquiv Γ (.existsFst (.existsFst p))
      (.existsFst (.existsFst (.pull (.swapLast A B C) p))) where
  mp :=
    let sl' := RMor.swapLast A C B
    have hFst' : MorEq (.comp (.fst A B) (.fst (.prod A B) C))
        (.comp (.comp (.fst A C) (.fst (.prod A C) B)) sl') :=
      .symm (.trans (.compAssoc _ _ _)
        (.trans (.compCongr (.refl _) (.fstPair _ _)) (.fstPair _ _)))
    .existsIntro (.existsIntro
      (.trans (.pullIdR p)
        (.trans (.pullMorEq (.symm (.swapLastInv A C B)) p)
          (.trans (.pullCompR sl' (.swapLast A B C) p)
            (.trans (.pullMono sl'
                (.trans (.existsUnit (.pull (.swapLast A B C) p))
                  (.pullMono (.fst (.prod A C) B)
                    (.existsUnit (.existsFst (.pull (.swapLast A B C) p))))))
              (.trans (.pullCompL sl' (.fst (.prod A C) B) _)
                (.trans (.pullCompL (.comp (.fst (.prod A C) B) sl') (.fst A C) _)
                  (.trans (.pullMorEq (.trans (.symm (.compAssoc _ _ _)) (.symm hFst')) _)
                    (.pullCompR (.fst (.prod A B) C) (.fst A B) _)))))))))
  mpr :=
    have hFst : MorEq (.comp (.fst A C) (.fst (.prod A C) B))
        (.comp (.comp (.fst A B) (.fst (.prod A B) C)) (.swapLast A B C)) :=
      .symm (.trans (.compAssoc _ _ _)
        (.trans (.compCongr (.refl _) (.fstPair _ _)) (.fstPair _ _)))
    .existsIntro (.existsIntro
      (.trans (.pullMono (.swapLast A B C)
          (.trans (.existsUnit p) (.pullMono (.fst (.prod A B) C) (.existsUnit (.existsFst p)))))
        (.trans (.pullCompL (.swapLast A B C) (.fst (.prod A B) C) _)
          (.trans (.pullCompL (.comp (.fst (.prod A B) C) (.swapLast A B C)) (.fst A B) _)
            (.trans (.pullMorEq (.trans (.symm (.compAssoc _ _ _)) (.symm hFst)) _)
              (.pullCompR (.fst (.prod A C) B) (.fst A C) _))))))

/-- Unpacking a paired existential `∃(b, c). p(a, (b, c)) ↔ ∃b ∃c. p(a, (b, c))`. -/
def existsPairEquiv {Γ : RelTheory} {A B C : RType} (p : RPred (.prod A (.prod B C))) :
    RelEquiv Γ (.existsFst p) (.existsFst (.existsFst (.pull (.assocR A B C) p))) where
  mp :=
    have hFst : MorEq (.comp (.comp (.fst A B) (.fst (.prod A B) C)) (.assocL A B C))
        (.fst A (.prod B C)) :=
      .trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.fstPair _ _))
    .existsIntro
      (.trans (.pullIdR p)
        (.trans (.pullMorEq (.symm (.assocRL A B C)) p)
          (.trans (.pullCompR (.assocL A B C) (.assocR A B C) p)
            (.trans (.pullMono (.assocL A B C)
                (.trans (.existsUnit (.pull (.assocR A B C) p))
                  (.pullMono (.fst (.prod A B) C)
                    (.existsUnit (.existsFst (.pull (.assocR A B C) p))))))
              (.trans (.pullCompL (.assocL A B C) (.fst (.prod A B) C) _)
                (.trans (.pullCompL (.comp (.fst (.prod A B) C) (.assocL A B C)) (.fst A B) _)
                  (.pullMorEq (.trans (.symm (.compAssoc _ _ _)) hFst) _)))))))
  mpr :=
    have hFst : MorEq (.comp (.fst A (.prod B C)) (.assocR A B C))
        (.comp (.fst A B) (.fst (.prod A B) C)) :=
      .fstPair _ _
    .existsIntro (.existsIntro
      (.trans (.pullMono (.assocR A B C) (.existsUnit p))
        (.trans (.pullCompL (.assocR A B C) (.fst A (.prod B C)) (.existsFst p))
          (.trans (.pullMorEq hFst (.existsFst p))
            (.pullCompR (.fst (.prod A B) C) (.fst A B) (.existsFst p))))))

/-- Lawvere equality with arbitrary parameter `A`:
`m₁(a) = m₂(a) ∧ q(a, m₂(a)) ⊢ q(a, m₁(a))`. -/
def eqSubstOn {Γ : RelTheory} {A B : RType} (m₁ m₂ : RMor A B) (q : RPred (.prod A B)) :
    RelProof Γ
      (.and (.pull (.pair m₁ m₂) (.eq B)) (.pull (.pair (.id A) m₂) q))
      (.pull (.pair (.id A) m₁) q) :=
  let k : RMor A (.prod (.prod A B) (.prod A B)) :=
    .pair (.pair (.id A) m₁) (.pair (.id A) m₂)
  have hL : MorEq (.comp (.eqProdL A B) k) (.diag A) :=
    .trans (.pairComp _ _ k)
      (.pairCongr
        (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.fstPair _ _)))
        (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.sndPair _ _)) (.fstPair _ _))))
  have hR : MorEq (.comp (.eqProdR A B) k) (.pair m₁ m₂) :=
    .trans (.pairComp _ _ k)
      (.pairCongr
        (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.sndPair _ _)))
        (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.sndPair _ _)) (.sndPair _ _))))
  have hEqPair : RelProof Γ (.pull (.pair m₁ m₂) (.eq B)) (.pull k (.eq (.prod A B))) :=
    .trans
      (.andIntro
        (.trans (.topIntro _)
          (.trans (.eqRefl A)
            (.trans (.pullMorEq hL.symm (.eq A)) (.pullCompR k (.eqProdL A B) (.eq A)))))
        (.trans (.pullMorEq hR.symm (.eq B)) (.pullCompR k (.eqProdR A B) (.eq B))))
      (.trans (.pullAndL k _ _) (.pullMono k (.eqProd A B)))
  have hSnd : RelProof Γ (.pull (.pair (.id A) m₂) q) (.pull k (.pull (.snd _ _) q)) :=
    .trans (.pullMorEq (.symm (.sndPair _ _)) q) (.pullCompR k (.snd _ _) q)
  have hFst : RelProof Γ (.pull k (.pull (.fst _ _) q)) (.pull (.pair (.id A) m₁) q) :=
    .trans (.pullCompL k (.fst _ _) q) (.pullMorEq (.fstPair _ _) q)
  .trans (.andMono hEqPair hSnd)
    (.trans (.pullAndL k (.eq (.prod A B)) (.pull (.snd _ _) q))
      (.trans (.pullMono k (.eqSubst q)) hFst))

def eqReflOf {Γ : RelTheory} {A B : RType} (m : RMor A B) :
    RelProof Γ (.top A) (.pull (.pair m m) (.eq B)) :=
  have h : MorEq (.comp (.diag B) m) (.pair m m) :=
    .trans (.pairComp (.id B) (.id B) m) (.pairCongr (.compIdL m) (.compIdL m))
  .trans (.pullTopR m)
    (.trans (.pullMono m (.eqRefl B))
      (.trans (.pullCompL m (.diag B) (.eq B)) (.pullMorEq h (.eq B))))

def eqSymmOn {Γ : RelTheory} {A B : RType} (m₁ m₂ : RMor A B) :
    RelProof Γ (.pull (.pair m₁ m₂) (.eq B)) (.pull (.pair m₂ m₁) (.eq B)) :=
  let q : RPred (.prod A B) := .pull (.pair (.comp m₂ (.fst A B)) (.snd A B)) (.eq B)
  have h2 : MorEq (.comp (.pair (.comp m₂ (.fst A B)) (.snd A B)) (.pair (.id A) m₂))
      (.pair m₂ m₂) :=
    .trans (.pairComp _ _ _)
      (.pairCongr
        (.trans (.compAssoc _ _ _)
          (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR m₂)))
        (.sndPair _ _))
  have h1 : MorEq (.comp (.pair (.comp m₂ (.fst A B)) (.snd A B)) (.pair (.id A) m₁))
      (.pair m₂ m₁) :=
    .trans (.pairComp _ _ _)
      (.pairCongr
        (.trans (.compAssoc _ _ _)
          (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR m₂)))
        (.sndPair _ _))
  .trans
    (.andIntro (.refl _)
      (.trans (.topIntro _)
        (.trans (eqReflOf m₂)
          (.trans (.pullMorEq h2.symm (.eq B)) (.pullCompR (.pair (.id A) m₂) _ (.eq B))))))
    (.trans (eqSubstOn m₁ m₂ q)
      (.trans (.pullCompL (.pair (.id A) m₁) _ (.eq B)) (.pullMorEq h1 (.eq B))))

def eqTransOn {Γ : RelTheory} {A B : RType} (m₁ m₂ m₃ : RMor A B) :
    RelProof Γ (.and (.pull (.pair m₁ m₂) (.eq B)) (.pull (.pair m₂ m₃) (.eq B)))
      (.pull (.pair m₁ m₃) (.eq B)) :=
  let q : RPred (.prod A B) := .pull (.pair (.snd A B) (.comp m₃ (.fst A B))) (.eq B)
  have h2 : MorEq (.comp (.pair (.snd A B) (.comp m₃ (.fst A B))) (.pair (.id A) m₂))
      (.pair m₂ m₃) :=
    .trans (.pairComp _ _ _)
      (.pairCongr (.sndPair _ _)
        (.trans (.compAssoc _ _ _)
          (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR m₃))))
  have h1 : MorEq (.comp (.pair (.snd A B) (.comp m₃ (.fst A B))) (.pair (.id A) m₁))
      (.pair m₁ m₃) :=
    .trans (.pairComp _ _ _)
      (.pairCongr (.sndPair _ _)
        (.trans (.compAssoc _ _ _)
          (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR m₃))))
  .trans
    (.andMono (.refl _)
      (.trans (.pullMorEq h2.symm (.eq B)) (.pullCompR (.pair (.id A) m₂) _ (.eq B))))
    (.trans (eqSubstOn m₁ m₂ q)
      (.trans (.pullCompL (.pair (.id A) m₁) _ (.eq B)) (.pullMorEq h1 (.eq B))))

def eqCongrOn {Γ : RelTheory} {A B C : RType} (f : RMor B C) (m₁ m₂ : RMor A B) :
    RelProof Γ (.pull (.pair m₁ m₂) (.eq B))
      (.pull (.pair (.comp f m₁) (.comp f m₂)) (.eq C)) :=
  let q : RPred (.prod A B) :=
    .pull (.pair (.comp f (.snd A B)) (.comp (.comp f m₂) (.fst A B))) (.eq C)
  have h2 : MorEq (.comp (.pair (.comp f (.snd A B)) (.comp (.comp f m₂) (.fst A B)))
      (.pair (.id A) m₂)) (.pair (.comp f m₂) (.comp f m₂)) :=
    .trans (.pairComp _ _ _)
      (.pairCongr
        (.trans (.compAssoc _ _ _) (.compCongr (.refl f) (.sndPair _ _)))
        (.trans (.compAssoc _ _ _)
          (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR _))))
  have h1 : MorEq (.comp (.pair (.comp f (.snd A B)) (.comp (.comp f m₂) (.fst A B)))
      (.pair (.id A) m₁)) (.pair (.comp f m₁) (.comp f m₂)) :=
    .trans (.pairComp _ _ _)
      (.pairCongr
        (.trans (.compAssoc _ _ _) (.compCongr (.refl f) (.sndPair _ _)))
        (.trans (.compAssoc _ _ _)
          (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR _))))
  .trans
    (.andIntro (.refl _)
      (.trans (.topIntro _)
        (.trans (eqReflOf (.comp f m₂))
          (.trans (.pullMorEq h2.symm (.eq C)) (.pullCompR (.pair (.id A) m₂) _ (.eq C))))))
    (.trans (eqSubstOn m₁ m₂ q)
      (.trans (.pullCompL (.pair (.id A) m₁) _ (.eq C)) (.pullMorEq h1 (.eq C))))

def eqSubstSimple {Γ : RelTheory} {A B : RType} (m₁ m₂ : RMor A B) (p : RPred B) :
    RelProof Γ (.and (.pull (.pair m₁ m₂) (.eq B)) (.pull m₂ p)) (.pull m₁ p) :=
  .trans (.andMono (.refl _)
    (.trans (.pullMorEq (.symm (.sndPair (.id A) m₂)) p)
      (.pullCompR (.pair (.id A) m₂) (.snd A B) p)))
    (.trans (eqSubstOn m₁ m₂ (.pull (.snd A B) p))
      (.trans (.pullCompL (.pair (.id A) m₁) (.snd A B) p)
        (.pullMorEq (.sndPair (.id A) m₁) p)))

/-! ## Section 3: Total functional relations (`IsFunRel`) and relational image (`relImg`) -/

def _root_.Hstar.Observation.Completion.RelHorn.RMor.dupArg (A B : RType) :
    RMor (.prod (.prod A B) B) (.prod A B) :=
  .pair (.comp (.fst A B) (.fst (.prod A B) B)) (.snd (.prod A B) B)

def _root_.Hstar.Observation.Completion.RelHorn.RMor.dupOut (A B : RType) :
    RMor (.prod (.prod A B) B) (.prod B B) :=
  .pair (.comp (.snd A B) (.fst (.prod A B) B)) (.snd (.prod A B) B)

/-- Internal witness inside `RelProof Γ` that a binary relation `R : RPred (A × B)`
is both **total** (`∀ a, ∃ b, R(a, b)`) and **functional** (`R(a, y₁) ∧ R(a, y₂) → y₁ = y₂`). -/
structure IsFunRel (Γ : RelTheory) {A B : RType} (R : RPred (.prod A B)) where
  total : RelProof Γ (.top A) (.existsFst R)
  func : RelProof Γ
    (.and (.pull (.fst (.prod A B) B) R) (.pull (.dupArg A B) R))
    (.pull (.dupOut A B) (.eq B))

/-- Relational direct image / substitution along `R : Rel(A, B)`:
`relImg R P (a) :≡ ∃ b, R(a, b) ∧ P(b)`. -/
def relImg {A B : RType} (R : RPred (.prod A B)) (P : RPred B) : RPred A :=
  .existsFst (.and R (.pull (.snd A B) P))

/-- Pairing of two relations with shared input:
`pairRel R S (a, (b, c)) :≡ R(a, b) ∧ S(a, c)`. -/
def pairRel {A B C : RType} (R : RPred (.prod A B)) (S : RPred (.prod A C)) :
    RPred (.prod A (.prod B C)) :=
  .and (.pull (.pair (.fst A (.prod B C)) (.comp (.fst B C) (.snd A (.prod B C)))) R)
       (.pull (.pair (.fst A (.prod B C)) (.comp (.snd B C) (.snd A (.prod B C)))) S)

/-- Lifting a relation `R : Rel(A, B)` under a bound variable `C`:
`liftRel R C ((a, c), (b, c')) :≡ R(a, b) ∧ c = c'`. -/
def liftRel {A B : RType} (R : RPred (.prod A B)) (C : RType) :
    RPred (.prod (.prod A C) (.prod B C)) :=
  pairRel (.pull (.prodL (.fst A C)) R) (.graph (.snd A C))

def IsFunRel.ofEquiv {Γ : RelTheory} {A B : RType} {R S : RPred (.prod A B)}
    (hR : IsFunRel Γ R) (e : RelEquiv Γ R S) : IsFunRel Γ S where
  total := .trans hR.total (.existsMono e.mp)
  func := .trans (.andMono (.pullMono _ e.mpr) (.pullMono _ e.mpr)) hR.func

def IsFunRel.graph {Γ : RelTheory} {A B : RType} (m : RMor A B) :
    IsFunRel Γ (.graph m) where
  total := .graphTotal m
  func :=
    let p1 : RMor (.prod (.prod A B) B) B := .comp m (.comp (.fst A B) (.fst (.prod A B) B))
    let y1 : RMor (.prod (.prod A B) B) B := .comp (.snd A B) (.fst (.prod A B) B)
    let y2 : RMor (.prod (.prod A B) B) B := .snd (.prod A B) B
    have h1 : MorEq (.comp (.prodL m) (.fst (.prod A B) B)) (.pair p1 y1) :=
      .trans (.pairComp (.comp m (.fst A B)) (.snd A B) (.fst (.prod A B) B))
        (.pairCongr (.compAssoc m (.fst A B) (.fst (.prod A B) B)) (.refl _))
    have h2 : MorEq (.comp (.prodL m) (.dupArg A B)) (.pair p1 y2) :=
      .trans (.prodLPair _ _ m) (.refl _)
    .trans
      (.andMono
        (.trans (.pullCompL (.fst (.prod A B) B) (.prodL m) (.eq B))
          (.trans (.pullMorEq h1 (.eq B)) (eqSymmOn p1 y1)))
        (.trans (.pullCompL (.dupArg A B) (.prodL m) (.eq B))
          (.pullMorEq h2 (.eq B))))
      (eqTransOn y1 p1 y2)

def IsFunRel.pullL {Γ : RelTheory} {A' A B : RType} (m : RMor A' A)
    {R : RPred (.prod A B)} (hR : IsFunRel Γ R) :
    IsFunRel Γ (.pull (.prodL m) R) where
  total :=
    .trans (.pullTopR m)
      (.trans (.pullMono m hR.total) (.beckChevalleyExists m R))
  func :=
    let k : RMor (.prod (.prod A' B) B) (.prod (.prod A B) B) := .prodL (.prodL m)
    have h1 : MorEq (.comp (.prodL m) (.fst (.prod A' B) B))
        (.comp (.fst (.prod A B) B) k) :=
      .symm (.fstProdL (.prodL m))
    have h2 : MorEq (.comp (.prodL m) (.dupArg A' B)) (.comp (.dupArg A B) k) := by
      have hFst : MorEq (.comp (.fst A B) (.comp (.fst (.prod A B) B) k))
          (.comp m (.comp (.fst A' B) (.fst (.prod A' B) B))) :=
        .trans (.compCongr (.refl _) (.fstProdL (.prodL m)))
          (.trans (.symm (.compAssoc _ _ _))
            (.trans (.compCongr (.fstProdL m) (.refl _)) (.compAssoc _ _ _)))
      refine .trans (.prodLPair _ _ m) (.symm (.trans (.pairComp _ _ k) (.pairCongr ?_ (.sndProdL _))))
      exact .trans (.compAssoc _ _ _) hFst
    have hOut : MorEq (.comp (.dupOut A B) k) (.dupOut A' B) := by
      have hSnd : MorEq (.comp (.snd A B) (.comp (.fst (.prod A B) B) k))
          (.comp (.snd A' B) (.fst (.prod A' B) B)) :=
        .trans (.compCongr (.refl _) (.fstProdL (.prodL m)))
          (.trans (.symm (.compAssoc _ _ _)) (.compCongr (.sndProdL m) (.refl _)))
      exact .trans (.pairComp _ _ k) (.pairCongr (.trans (.compAssoc _ _ _) hSnd) (.sndProdL _))
    .trans
      (.andMono
        (.trans (.pullCompL _ _ R) (.trans (.pullMorEq h1 R) (.pullCompR k _ R)))
        (.trans (.pullCompL _ _ R) (.trans (.pullMorEq h2 R) (.pullCompR k _ R))))
      (.trans (.pullAndL k _ _)
        (.trans (.pullMono k hR.func)
          (.trans (.pullCompL k (.dupOut A B) (.eq B)) (.pullMorEq hOut (.eq B)))))

def IsFunRel.funcAt {Γ : RelTheory} {A B C : RType} {R : RPred (.prod A B)}
    (hR : IsFunRel Γ R) (f : RMor C A) (m₁ m₂ : RMor C B) :
    RelProof Γ (.and (.pull (.pair f m₁) R) (.pull (.pair f m₂) R))
      (.pull (.pair m₁ m₂) (.eq B)) :=
  let k : RMor C (.prod (.prod A B) B) := .pair (.pair f m₁) m₂
  have h1 : MorEq (.comp (.fst (.prod A B) B) k) (.pair f m₁) := .fstPair _ _
  have h2 : MorEq (.comp (.dupArg A B) k) (.pair f m₂) :=
    .trans (.pairComp _ _ k)
      (.pairCongr
        (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.fstPair _ _)))
        (.sndPair _ _))
  have h3 : MorEq (.comp (.dupOut A B) k) (.pair m₁ m₂) :=
    .trans (.pairComp _ _ k)
      (.pairCongr
        (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.sndPair _ _)))
        (.sndPair _ _))
  .trans
    (.andMono
      (.trans (.pullMorEq h1.symm R) (.pullCompR k _ R))
      (.trans (.pullMorEq h2.symm R) (.pullCompR k _ R)))
    (.trans (.pullAndL k _ _)
      (.trans (.pullMono k hR.func)
        (.trans (.pullCompL k (.dupOut A B) (.eq B)) (.pullMorEq h3 (.eq B)))))

def IsFunRel.pair {Γ : RelTheory} {A B C : RType}
    {R : RPred (.prod A B)} {S : RPred (.prod A C)}
    (hR : IsFunRel Γ R) (hS : IsFunRel Γ S) :
    IsFunRel Γ (pairRel R S) where
  total := by
    let step1 : RelProof Γ (.top A) (.and (.existsFst R) (.existsFst S)) :=
      .andIntro hR.total hS.total
    let step2 : RelProof Γ (.and (.existsFst R) (.existsFst S))
        (.existsFst (.and R (.pull (.fst A B) (.existsFst S)))) :=
      (existsAndL R (.existsFst S)).mp
    let step3 : RelProof Γ (.and R (.pull (.fst A B) (.existsFst S)))
        (.existsFst (.and (.pull (.fst (.prod A B) C) R)
          (.pull (.prodL (.fst A B)) S))) :=
      .trans (.andMono (.refl R) (.beckChevalleyExists (.fst A B) S))
        (existsAndR R (.pull (.prodL (.fst A B)) S)).mp
    have hR' : MorEq (.comp (.pair (.fst A (.prod B C)) (.comp (.fst B C) (.snd A (.prod B C))))
        (.assocR A B C)) (.fst (.prod A B) C) :=
      .trans (.pairComp _ _ (.assocR A B C))
        (.trans (.pairCongr (.fstPair _ _)
            (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.sndPair _ _)) (.fstPair _ _))))
          (.trans (.symm (.pairComp (.fst A B) (.snd A B) (.fst (.prod A B) C)))
            (.trans (.compCongr (.pairEta A B) (.refl _)) (.compIdL _))))
    have hS' : MorEq (.comp (.pair (.fst A (.prod B C)) (.comp (.snd B C) (.snd A (.prod B C))))
        (.assocR A B C)) (.prodL (.fst A B)) := by
      refine .trans (.pairComp _ _ (.assocR A B C)) (.pairCongr ?_ ?_)
      · exact .fstPair _ _
      · exact .trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.sndPair _ _)) (.sndPair _ _))
    let step4 : RelProof Γ
        (.and (.pull (.fst (.prod A B) C) R) (.pull (.prodL (.fst A B)) S))
        (.pull (.assocR A B C) (pairRel R S)) :=
      .trans
        (.andMono
          (.trans (.pullMorEq hR'.symm R) (.pullCompR (.assocR A B C) _ R))
          (.trans (.pullMorEq hS'.symm S) (.pullCompR (.assocR A B C) _ S)))
        (.pullAndL (.assocR A B C) _ _)
    exact .trans step1
      (.trans step2
        (.trans (.existsMono (.trans step3 (.existsMono step4)))
          (existsPairEquiv (pairRel R S)).mpr))
  func := by
    let X := RType.prod (.prod A (.prod B C)) (.prod B C)
    let aM : RMor X A := .comp (.fst A (.prod B C)) (.fst (.prod A (.prod B C)) (.prod B C))
    let b1 : RMor X B := .comp (.fst B C) (.comp (.snd A (.prod B C)) (.fst (.prod A (.prod B C)) (.prod B C)))
    let c1 : RMor X C := .comp (.snd B C) (.comp (.snd A (.prod B C)) (.fst (.prod A (.prod B C)) (.prod B C)))
    let b2 : RMor X B := .comp (.fst B C) (.snd (.prod A (.prod B C)) (.prod B C))
    let c2 : RMor X C := .comp (.snd B C) (.snd (.prod A (.prod B C)) (.prod B C))
    have hR1 : MorEq (.comp (.pair (.fst A (.prod B C)) (.comp (.fst B C) (.snd A (.prod B C))))
        (.fst (.prod A (.prod B C)) (.prod B C))) (.pair aM b1) :=
      .trans (.pairComp _ _ _) (.pairCongr (.refl _) (.compAssoc _ _ _))
    have hS1 : MorEq (.comp (.pair (.fst A (.prod B C)) (.comp (.snd B C) (.snd A (.prod B C))))
        (.fst (.prod A (.prod B C)) (.prod B C))) (.pair aM c1) :=
      .trans (.pairComp _ _ _) (.pairCongr (.refl _) (.compAssoc _ _ _))
    have hR2 : MorEq (.comp (.pair (.fst A (.prod B C)) (.comp (.fst B C) (.snd A (.prod B C))))
        (.dupArg A (.prod B C))) (.pair aM b2) :=
      .trans (.pairComp _ _ _)
        (.pairCongr (.fstPair _ _)
          (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.sndPair _ _))))
    have hS2 : MorEq (.comp (.pair (.fst A (.prod B C)) (.comp (.snd B C) (.snd A (.prod B C))))
        (.dupArg A (.prod B C))) (.pair aM c2) :=
      .trans (.pairComp _ _ _)
        (.pairCongr (.fstPair _ _)
          (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.sndPair _ _))))
    have hEqL : MorEq (.comp (.eqProdL B C) (.dupOut A (.prod B C))) (.pair b1 b2) :=
      .trans (.pairComp _ _ _)
        (.pairCongr
          (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.fstPair _ _)))
          (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.sndPair _ _))))
    have hEqR : MorEq (.comp (.eqProdR B C) (.dupOut A (.prod B C))) (.pair c1 c2) :=
      .trans (.pairComp _ _ _)
        (.pairCongr
          (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.fstPair _ _)))
          (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.sndPair _ _))))
    let dR : RelProof Γ
        (.and (.pull (.fst (.prod A (.prod B C)) (.prod B C)) (pairRel R S))
              (.pull (.dupArg A (.prod B C)) (pairRel R S)))
        (.pull (.pair b1 b2) (.eq B)) :=
      .trans
        (.andMono
          (.trans (.pullMono _ (.andElimL _ _)) (.trans (.pullCompL _ _ R) (.pullMorEq hR1 R)))
          (.trans (.pullMono _ (.andElimL _ _)) (.trans (.pullCompL _ _ R) (.pullMorEq hR2 R))))
        (hR.funcAt aM b1 b2)
    let dS : RelProof Γ
        (.and (.pull (.fst (.prod A (.prod B C)) (.prod B C)) (pairRel R S))
              (.pull (.dupArg A (.prod B C)) (pairRel R S)))
        (.pull (.pair c1 c2) (.eq C)) :=
      .trans
        (.andMono
          (.trans (.pullMono _ (.andElimR _ _)) (.trans (.pullCompL _ _ S) (.pullMorEq hS1 S)))
          (.trans (.pullMono _ (.andElimR _ _)) (.trans (.pullCompL _ _ S) (.pullMorEq hS2 S))))
        (hS.funcAt aM c1 c2)
    exact .trans
      (.andIntro
        (.trans dR (.trans (.pullMorEq hEqL.symm (.eq B)) (.pullCompR _ (.eqProdL B C) (.eq B))))
        (.trans dS (.trans (.pullMorEq hEqR.symm (.eq C)) (.pullCompR _ (.eqProdR B C) (.eq C)))))
      (.trans (.pullAndL _ _ _) (.pullMono _ (.eqProd B C)))

def IsFunRel.lift {Γ : RelTheory} {A B : RType} {R : RPred (.prod A B)}
    (hR : IsFunRel Γ R) (C : RType) : IsFunRel Γ (liftRel R C) :=
  (hR.pullL (.fst A C)).pair (.graph (.snd A C))

def IsFunRel.comp {Γ : RelTheory} {A B C : RType}
    {R : RPred (.prod A B)} {S : RPred (.prod B C)}
    (hR : IsFunRel Γ R) (hS : IsFunRel Γ S) :
    IsFunRel Γ (.relComp R S) where
  total := by
    let hBS : RelProof Γ (.top (.prod A B)) (.existsFst (.pull (.prodL (.snd A B)) S)) :=
      .trans (.pullTopR (.snd A B))
        (.trans (.pullMono (.snd A B) hS.total) (.beckChevalleyExists (.snd A B) S))
    let h1 : RelProof Γ R (.existsFst (.and (.pull (.fst (.prod A B) C) R)
        (.pull (.prodL (.snd A B)) S))) :=
      .trans (.andIntro (.refl R) (.trans (.topIntro R) hBS))
        (existsAndR R (.pull (.prodL (.snd A B)) S)).mp
    let hCL' : MorEq (.comp (.compLeft A B C) (.swapLast A C B)) (.fst (.prod A B) C) := by
      let s := RMor.swapLast A C B
      have hf : MorEq (.comp (.fst (.prod A C) B) s)
          (.pair (.comp (.fst A B) (.fst (.prod A B) C)) (.snd (.prod A B) C)) := .fstPair _ _
      have hs : MorEq (.comp (.snd (.prod A C) B) s)
          (.comp (.snd A B) (.fst (.prod A B) C)) := .sndPair _ _
      exact .trans (.pairComp _ _ s)
        (.trans (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) hf) (.fstPair _ _))) hs)
          (.trans (.symm (.pairComp (.fst A B) (.snd A B) (.fst (.prod A B) C)))
            (.trans (.compCongr (.pairEta A B) (.refl _)) (.compIdL _))))
    let hCR' : MorEq (.comp (.compRight A B C) (.swapLast A C B)) (.prodL (.snd A B)) := by
      let s := RMor.swapLast A C B
      have hf : MorEq (.comp (.fst (.prod A C) B) s)
          (.pair (.comp (.fst A B) (.fst (.prod A B) C)) (.snd (.prod A B) C)) := .fstPair _ _
      have hs : MorEq (.comp (.snd (.prod A C) B) s)
          (.comp (.snd A B) (.fst (.prod A B) C)) := .sndPair _ _
      refine .trans (.pairComp _ _ s) (.pairCongr hs ?_)
      exact .trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) hf) (.sndPair _ _))
    let hBody : RelProof Γ
        (.and (.pull (.fst (.prod A B) C) R) (.pull (.prodL (.snd A B)) S))
        (.pull (.swapLast A C B) (.and (.pull (.compLeft A B C) R) (.pull (.compRight A B C) S))) :=
      .trans
        (.andMono
          (.trans (.pullMorEq hCL'.symm R) (.pullCompR (.swapLast A C B) (.compLeft A B C) R))
          (.trans (.pullMorEq hCR'.symm S) (.pullCompR (.swapLast A C B) (.compRight A B C) S)))
        (.pullAndL (.swapLast A C B) _ _)
    exact .trans hR.total
      (.trans (.existsMono (.trans h1 (.existsMono hBody)))
        (existsSwap (.and (.pull (.compLeft A B C) R) (.pull (.compRight A B C) S))).mpr)
  func := by
    let X := RType.prod (.prod A C) C
    let body := RPred.and (.pull (.compLeft A B C) R) (.pull (.compRight A B C) S)
    let e1 : RelProof Γ (.pull (.fst (.prod A C) C) (.existsFst body))
        (.existsFst (.pull (.prodL (.fst (.prod A C) C)) body)) :=
      .beckChevalleyExists (.fst (.prod A C) C) body
    let e2 : RelProof Γ (.pull (.dupArg A C) (.existsFst body))
        (.existsFst (.pull (.prodL (.dupArg A C)) body)) :=
      .beckChevalleyExists (.dupArg A C) body
    let Y := RType.prod (.prod X B) B
    let aM : RMor Y A := .comp (.fst A C) (.comp (.fst (.prod A C) C) (.comp (.fst X B) (.fst (.prod X B) B)))
    let c1 : RMor Y C := .comp (.snd A C) (.comp (.fst (.prod A C) C) (.comp (.fst X B) (.fst (.prod X B) B)))
    let c2 : RMor Y C := .comp (.snd (.prod A C) C) (.comp (.fst X B) (.fst (.prod X B) B))
    let b1 : RMor Y B := .comp (.snd X B) (.fst (.prod X B) B)
    let b2 : RMor Y B := .snd (.prod X B) B
    let m1 : RMor Y (.prod (.prod A C) B) := .comp (.prodL (.fst (.prod A C) C)) (.fst (.prod X B) B)
    let m2 : RMor Y (.prod (.prod A C) B) := .comp (.prodL (.dupArg A C)) (.prodL (.fst X B))
    have hR1 : MorEq (.comp (.compLeft A B C) m1) (.pair aM b1) := by
      have hf : MorEq (.comp (.fst (.prod A C) B) m1)
          (.comp (.fst (.prod A C) C) (.comp (.fst X B) (.fst (.prod X B) B))) :=
        .trans (.symm (.compAssoc _ _ _))
          (.trans (.compCongr (.fstProdL _) (.refl _)) (.compAssoc _ _ _))
      have hs : MorEq (.comp (.snd (.prod A C) B) m1) b1 :=
        .trans (.symm (.compAssoc _ _ _)) (.compCongr (.sndProdL _) (.refl _))
      exact .trans (.pairComp _ _ m1) (.pairCongr (.trans (.compAssoc _ _ _) (.compCongr (.refl _) hf)) hs)
    have hS1 : MorEq (.comp (.compRight A B C) m1) (.pair b1 c1) := by
      have hf : MorEq (.comp (.fst (.prod A C) B) m1)
          (.comp (.fst (.prod A C) C) (.comp (.fst X B) (.fst (.prod X B) B))) :=
        .trans (.symm (.compAssoc _ _ _))
          (.trans (.compCongr (.fstProdL _) (.refl _)) (.compAssoc _ _ _))
      have hs : MorEq (.comp (.snd (.prod A C) B) m1) b1 :=
        .trans (.symm (.compAssoc _ _ _)) (.compCongr (.sndProdL _) (.refl _))
      exact .trans (.pairComp _ _ m1) (.pairCongr hs (.trans (.compAssoc _ _ _) (.compCongr (.refl _) hf)))
    have hR2 : MorEq (.comp (.compLeft A B C) m2) (.pair aM b2) := by
      have hf : MorEq (.comp (.fst (.prod A C) B) m2)
          (.comp (.dupArg A C) (.comp (.fst X B) (.fst (.prod X B) B))) :=
        .trans (.symm (.compAssoc _ _ _))
          (.trans (.compCongr (.fstProdL _) (.refl _))
            (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.fstProdL _))))
      have hs : MorEq (.comp (.snd (.prod A C) B) m2) b2 :=
        .trans (.symm (.compAssoc _ _ _))
          (.trans (.compCongr (.sndProdL _) (.refl _)) (.sndProdL _))
      refine .trans (.pairComp _ _ m2) (.pairCongr ?_ hs)
      refine .trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) hf) ?_)
      exact .trans (.symm (.compAssoc _ _ _))
        (.trans (.compCongr (.fstPair _ _) (.refl _)) (.compAssoc _ _ _))
    have hS2 : MorEq (.comp (.compRight A B C) m2) (.pair b2 c2) := by
      have hf : MorEq (.comp (.fst (.prod A C) B) m2)
          (.comp (.dupArg A C) (.comp (.fst X B) (.fst (.prod X B) B))) :=
        .trans (.symm (.compAssoc _ _ _))
          (.trans (.compCongr (.fstProdL _) (.refl _))
            (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.fstProdL _))))
      have hs : MorEq (.comp (.snd (.prod A C) B) m2) b2 :=
        .trans (.symm (.compAssoc _ _ _))
          (.trans (.compCongr (.sndProdL _) (.refl _)) (.sndProdL _))
      refine .trans (.pairComp _ _ m2) (.pairCongr hs ?_)
      refine .trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) hf) ?_)
      exact .trans (.symm (.compAssoc _ _ _)) (.compCongr (.sndPair _ _) (.refl _))
    have hOut : MorEq (.comp (.dupOut A C) (.comp (.fst X B) (.fst (.prod X B) B))) (.pair c1 c2) :=
      .trans (.pairComp _ _ _) (.pairCongr (.compAssoc _ _ _) (.refl _))
    let P1 := RPred.pull (.fst (.prod X B) B) (.pull (.prodL (.fst (.prod A C) C)) body)
    let P2 := RPred.pull (.prodL (.fst X B)) (.pull (.prodL (.dupArg A C)) body)
    let dR1 : RelProof Γ (.and P1 P2) (.pull (.pair aM b1) R) :=
      .trans (.andElimL P1 P2)
        (.trans (.pullCompL _ _ body)
          (.trans (.pullMono m1 (.andElimL _ _)) (.trans (.pullCompL m1 _ R) (.pullMorEq hR1 R))))
    let dS1 : RelProof Γ (.and P1 P2) (.pull (.pair b1 c1) S) :=
      .trans (.andElimL P1 P2)
        (.trans (.pullCompL _ _ body)
          (.trans (.pullMono m1 (.andElimR _ _)) (.trans (.pullCompL m1 _ S) (.pullMorEq hS1 S))))
    let dR2 : RelProof Γ (.and P1 P2) (.pull (.pair aM b2) R) :=
      .trans (.andElimR P1 P2)
        (.trans (.pullCompL _ _ body)
          (.trans (.pullMono m2 (.andElimL _ _)) (.trans (.pullCompL m2 _ R) (.pullMorEq hR2 R))))
    let dS2 : RelProof Γ (.and P1 P2) (.pull (.pair b2 c2) S) :=
      .trans (.andElimR P1 P2)
        (.trans (.pullCompL _ _ body)
          (.trans (.pullMono m2 (.andElimR _ _)) (.trans (.pullCompL m2 _ S) (.pullMorEq hS2 S))))
    let dEqB : RelProof Γ (.and P1 P2) (.pull (.pair b1 b2) (.eq B)) :=
      .trans (.andIntro dR1 dR2) (hR.funcAt aM b1 b2)
    let qS : RPred (.prod Y B) := .pull (.pair (.snd Y B) (.comp c2 (.fst Y B))) S
    have hq2 : MorEq (.comp (.pair (.snd Y B) (.comp c2 (.fst Y B))) (.pair (.id Y) b2))
        (.pair b2 c2) :=
      .trans (.pairComp _ _ _)
        (.pairCongr (.sndPair _ _)
          (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR c2))))
    have hq1 : MorEq (.comp (.pair (.snd Y B) (.comp c2 (.fst Y B))) (.pair (.id Y) b1))
        (.pair b1 c2) :=
      .trans (.pairComp _ _ _)
        (.pairCongr (.sndPair _ _)
          (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR c2))))
    let dS12 : RelProof Γ (.and P1 P2) (.pull (.pair b1 c2) S) :=
      .trans
        (.andIntro dEqB
          (.trans dS2 (.trans (.pullMorEq hq2.symm S) (.pullCompR (.pair (.id Y) b2) _ S))))
        (.trans (eqSubstOn b1 b2 qS) (.trans (.pullCompL (.pair (.id Y) b1) _ S) (.pullMorEq hq1 S)))
    let dEqC : RelProof Γ (.and P1 P2)
        (.pull (.fst (.prod X B) B) (.pull (.fst X B) (.pull (.dupOut A C) (.eq C)))) :=
      .trans (.andIntro dS1 dS12)
        (.trans (hS.funcAt b1 c1 c2)
          (.trans (.pullMorEq hOut.symm (.eq C))
            (.trans (.pullCompR (.comp (.fst X B) (.fst (.prod X B) B)) (.dupOut A C) (.eq C))
              (.pullCompR (.fst (.prod X B) B) (.fst X B) _))))
    exact .trans (.andMono e1 e2)
      (.trans (existsAndL _ _).mp
        (.existsIntro
          (.trans (.andMono (.refl _) (.beckChevalleyExists (.fst X B) _))
            (.trans (existsAndR _ _).mp (.existsIntro dEqC)))))

/-! ### Connective-preservation and relational-composition laws for `relImg` -/

def relImgMono {Γ : RelTheory} {A B : RType} (R : RPred (.prod A B)) {P Q : RPred B}
    (d : RelProof Γ P Q) : RelProof Γ (relImg R P) (relImg R Q) :=
  .existsMono (.andMono (.refl R) (.pullMono (.snd A B) d))

def relImgCongr {Γ : RelTheory} {A B : RType} {R₁ R₂ : RPred (.prod A B)} {P Q : RPred B}
    (eR : RelEquiv Γ R₁ R₂) (eP : RelEquiv Γ P Q) :
    RelEquiv Γ (relImg R₁ P) (relImg R₂ Q) :=
  .existsCongr (eR.andCongr (eP.pullCongr (.snd A B)))

def pairRelCongr {Γ : RelTheory} {A B C : RType}
    {R₁ R₂ : RPred (.prod A B)} {S₁ S₂ : RPred (.prod A C)}
    (eR : RelEquiv Γ R₁ R₂) (eS : RelEquiv Γ S₁ S₂) :
    RelEquiv Γ (pairRel R₁ S₁) (pairRel R₂ S₂) :=
  (eR.pullCongr _).andCongr (eS.pullCongr _)

def relCompCongr {Γ : RelTheory} {A B C : RType}
    {R₁ R₂ : RPred (.prod A B)} {S₁ S₂ : RPred (.prod B C)}
    (eR : RelEquiv Γ R₁ R₂) (eS : RelEquiv Γ S₁ S₂) :
    RelEquiv Γ (.relComp R₁ S₁) (.relComp R₂ S₂) :=
  .existsCongr ((eR.pullCongr _).andCongr (eS.pullCongr _))

def relImgBot {Γ : RelTheory} {A B : RType} (R : RPred (.prod A B)) :
    RelEquiv Γ (relImg R (.bot B)) (.bot A) where
  mp := .existsIntro (.trans (.andElimR _ _) (.trans (.pullBotL (.snd A B)) (.botElim _)))
  mpr := .botElim _

def relImgTop {Γ : RelTheory} {A B : RType} {R : RPred (.prod A B)} (hR : IsFunRel Γ R) :
    RelEquiv Γ (relImg R (.top B)) (.top A) where
  mp := .topIntro _
  mpr := .trans hR.total
    (.existsMono (.andIntro (.refl R) (.trans (.topIntro R) (.pullTopR (.snd A B)))))

def IsFunRel.elimImg {Γ : RelTheory} {A B : RType} {R : RPred (.prod A B)}
    (hR : IsFunRel Γ R) (P : RPred B) :
    RelProof Γ (.and R (.pull (.fst A B) (relImg R P))) (.pull (.snd A B) P) := by
  let Y := RType.prod (.prod A B) B
  let b1 : RMor Y B := .comp (.snd A B) (.fst (.prod A B) B)
  let b2 : RMor Y B := .snd (.prod A B) B
  have hSnd : MorEq (.comp (.snd A B) (.prodL (.fst A B))) b2 := .sndProdL _
  let body := RPred.and R (.pull (.snd A B) P)
  let d : RelProof Γ (.and (.pull (.fst (.prod A B) B) R) (.pull (.prodL (.fst A B)) body))
      (.pull (.fst (.prod A B) B) (.pull (.snd A B) P)) :=
    .trans
      (.andIntro
        (.trans (.andMono (.refl _) (.pullMono _ (.andElimL R _))) hR.func)
        (.trans (.andElimR _ _)
          (.trans (.pullMono _ (.andElimR R _))
            (.trans (.pullCompL _ (.snd A B) P) (.pullMorEq hSnd P)))))
      (.trans (eqSubstSimple b1 b2 P) (.pullCompR (.fst (.prod A B) B) (.snd A B) P))
  exact .trans (.andMono (.refl R) (.beckChevalleyExists (.fst A B) body))
    (.trans (existsAndR R _).mp (.existsIntro d))

def relImgAnd {Γ : RelTheory} {A B : RType} {R : RPred (.prod A B)} (hR : IsFunRel Γ R)
    (P Q : RPred B) :
    RelEquiv Γ (relImg R (.and P Q)) (.and (relImg R P) (relImg R Q)) where
  mp := .andIntro (relImgMono R (.andElimL P Q)) (relImgMono R (.andElimR P Q))
  mpr :=
    .trans (existsAndL _ (relImg R Q)).mp
      (.existsMono
        (.andIntro (.trans (.andElimL _ _) (.andElimL _ _))
          (.trans
            (.andIntro
              (.trans (.andElimL _ _) (.andElimR _ _))
              (.trans (.andMono (.andElimL _ _) (.refl _)) (hR.elimImg Q)))
            (.pullAndL (.snd A B) P Q))))

def relImgImpl {Γ : RelTheory} {A B : RType} {R : RPred (.prod A B)} (hR : IsFunRel Γ R)
    (P Q : RPred B) :
    RelEquiv Γ (relImg R (.impl P Q)) (.impl (relImg R P) (relImg R Q)) where
  mp :=
    .implIntro
      (.trans (existsAndL _ (relImg R P)).mp
        (.existsMono
          (.andIntro
            (.trans (.andElimL _ _) (.andElimL _ _))
            (.trans
              (.andIntro
                (.trans (.andElimL _ _) (.trans (.andElimR _ _) (.pullImplR (.snd A B) P Q)))
                (.trans (.andMono (.andElimL _ _) (.refl _)) (hR.elimImg P)))
              (.mp _ _)))))
  mpr :=
    let imp : RPred A := .impl (relImg R P) (relImg R Q)
    let hBody : RelProof Γ (.and (.pull (.fst A B) imp) R) (.pull (.snd A B) (.impl P Q)) :=
      .trans
        (.implIntro
          (.trans
            (.andIntro (.trans (.andElimL _ _) (.andElimR _ _))
              (.trans
                (.andIntro
                  (.trans (.andElimL _ _) (.andElimL _ _))
                  (.trans
                    (.andIntro (.trans (.andElimL _ _) (.andElimR _ _)) (.andElimR _ _))
                    (.existsUnit (.and R (.pull (.snd A B) P)))))
                (.trans (.pullAndL (.fst A B) imp (relImg R P))
                  (.pullMono (.fst A B) (.mp (relImg R P) (relImg R Q))))))
            (hR.elimImg Q)))
        (.pullImplL (.snd A B) P Q)
    .trans (.andIntro (.refl imp) (.trans (.topIntro imp) hR.total))
      (.trans (existsAndR imp R).mp
        (.existsMono (.andIntro (.andElimR _ _) hBody)))

def relImgLiftRel {Γ : RelTheory} {A B C : RType} (R : RPred (.prod A B))
    (P : RPred (.prod B C)) :
    RelEquiv Γ (relImg (liftRel R C) P)
      (.existsFst (.and (.pull (.prodL (.fst A C)) R)
        (.pull (.pair (.snd (.prod A C) B) (.comp (.snd A C) (.fst (.prod A C) B))) P))) where
  mp := by
    let Y := RType.prod (.prod (.prod A C) B) C
    let c1 : RMor Y C := .comp (.snd A C) (.comp (.fst (.prod A C) B) (.fst (.prod (.prod A C) B) C))
    let c2 : RMor Y C := .snd (.prod (.prod A C) B) C
    let bM : RMor Y B := .comp (.snd (.prod A C) B) (.fst (.prod (.prod A C) B) C)
    let rA := RMor.assocR (.prod A C) B C
    have hR : MorEq (.comp (.prodL (.fst A C))
        (.comp (.pair (.fst (.prod A C) (.prod B C)) (.comp (.fst B C) (.snd (.prod A C) (.prod B C)))) rA))
        (.comp (.prodL (.fst A C)) (.fst (.prod (.prod A C) B) C)) := by
      have h1 : MorEq (.comp (.pair (.fst (.prod A C) (.prod B C))
          (.comp (.fst B C) (.snd (.prod A C) (.prod B C)))) rA) (.fst (.prod (.prod A C) B) C) :=
        .trans (.pairComp _ _ rA)
          (.trans (.pairCongr (.fstPair _ _)
              (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.sndPair _ _)) (.fstPair _ _))))
            (.trans (.symm (.pairComp _ _ _)) (.trans (.compCongr (.pairEta _ _) (.refl _)) (.compIdL _))))
      exact .compCongr (.refl _) h1
    have hEqC : MorEq (.comp (.prodL (.snd A C))
        (.comp (.pair (.fst (.prod A C) (.prod B C)) (.comp (.snd B C) (.snd (.prod A C) (.prod B C)))) rA))
        (.pair c1 c2) := by
      have h1 : MorEq (.comp (.pair (.fst (.prod A C) (.prod B C))
          (.comp (.snd B C) (.snd (.prod A C) (.prod B C)))) rA)
          (.pair (.comp (.fst (.prod A C) B) (.fst (.prod (.prod A C) B) C)) c2) :=
        .trans (.pairComp _ _ rA)
          (.pairCongr (.fstPair _ _)
            (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.sndPair _ _)) (.sndPair _ _))))
      exact .trans (.compCongr (.refl _) h1) (.prodLPair _ _ (.snd A C))
    have hP2 : MorEq (.comp (.snd (.prod A C) (.prod B C)) rA) (.pair bM c2) := .sndPair _ _
    have hP1 : MorEq (.comp (.pair (.snd (.prod A C) B) (.comp (.snd A C) (.fst (.prod A C) B)))
        (.fst (.prod (.prod A C) B) C)) (.pair bM c1) :=
      .trans (.pairComp _ _ _) (.pairCongr (.refl _) (.compAssoc _ _ _))
    let body := RPred.and (liftRel R C) (.pull (.snd (.prod A C) (.prod B C)) P)
    let dR : RelProof Γ (.pull rA body)
        (.pull (.fst (.prod (.prod A C) B) C) (.pull (.prodL (.fst A C)) R)) :=
      .trans (.pullMono rA (.trans (.andElimL _ _) (.andElimL _ _)))
        (.trans (.pullCompL rA _ _)
          (.trans (.pullCompL _ (.prodL (.fst A C)) R)
            (.trans (.pullMorEq hR R) (.pullCompR (.fst (.prod (.prod A C) B) C) _ R))))
    let dEq : RelProof Γ (.pull rA body) (.pull (.pair c1 c2) (.eq C)) :=
      .trans (.pullMono rA (.trans (.andElimL _ _) (.andElimR _ _)))
        (.trans (.pullCompL rA _ _)
          (.trans (.pullCompL _ (.prodL (.snd A C)) (.eq C)) (.pullMorEq hEqC (.eq C))))
    let dP2 : RelProof Γ (.pull rA body) (.pull (.pair bM c2) P) :=
      .trans (.pullMono rA (.andElimR _ _))
        (.trans (.pullCompL rA (.snd _ _) P) (.pullMorEq hP2 P))
    let qP : RPred (.prod Y C) := .pull (.pair (.comp bM (.fst Y C)) (.snd Y C)) P
    have hq2 : MorEq (.comp (.pair (.comp bM (.fst Y C)) (.snd Y C)) (.pair (.id Y) c2)) (.pair bM c2) :=
      .trans (.pairComp _ _ _)
        (.pairCongr
          (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR bM)))
          (.sndPair _ _))
    have hq1 : MorEq (.comp (.pair (.comp bM (.fst Y C)) (.snd Y C)) (.pair (.id Y) c1)) (.pair bM c1) :=
      .trans (.pairComp _ _ _)
        (.pairCongr
          (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR bM)))
          (.sndPair _ _))
    let dP1 : RelProof Γ (.pull rA body)
        (.pull (.fst (.prod (.prod A C) B) C)
          (.pull (.pair (.snd (.prod A C) B) (.comp (.snd A C) (.fst (.prod A C) B))) P)) :=
      .trans (.andIntro dEq (.trans dP2 (.trans (.pullMorEq hq2.symm P) (.pullCompR _ _ P))))
        (.trans (eqSubstOn c1 c2 qP)
          (.trans (.pullCompL _ _ P)
            (.trans (.pullMorEq (.trans hq1 hP1.symm) P) (.pullCompR _ _ P))))
    exact .trans (existsPairEquiv body).mp
      (.existsMono (.existsIntro (.trans (.andIntro dR dP1) (.pullAndL _ _ _))))
  mpr := by
    let Z := RType.prod (.prod A C) B
    let wit : RMor Z C := .comp (.snd A C) (.fst (.prod A C) B)
    let rA := RMor.assocR (.prod A C) B C
    let s : RMor Z (.prod (.prod A C) (.prod B C)) := .comp rA (.pair (.id Z) wit)
    have hR : MorEq (.comp (.prodL (.fst A C))
        (.comp (.pair (.fst (.prod A C) (.prod B C)) (.comp (.fst B C) (.snd (.prod A C) (.prod B C)))) s))
        (.prodL (.fst A C)) := by
      have h1 : MorEq (.comp (.pair (.fst (.prod A C) (.prod B C))
          (.comp (.fst B C) (.snd (.prod A C) (.prod B C)))) rA) (.fst (.prod (.prod A C) B) C) :=
        .trans (.pairComp _ _ rA)
          (.trans (.pairCongr (.fstPair _ _)
              (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.sndPair _ _)) (.fstPair _ _))))
            (.trans (.symm (.pairComp _ _ _)) (.trans (.compCongr (.pairEta _ _) (.refl _)) (.compIdL _))))
      have h2 : MorEq (.comp (.pair (.fst (.prod A C) (.prod B C))
          (.comp (.fst B C) (.snd (.prod A C) (.prod B C)))) s) (.id Z) :=
        .trans (.symm (.compAssoc _ _ _))
          (.trans (.compCongr h1 (.refl _)) (.fstPair (.id Z) wit))
      exact .trans (.compCongr (.refl _) h2) (.compIdR _)
    have hEqC : MorEq (.comp (.prodL (.snd A C))
        (.comp (.pair (.fst (.prod A C) (.prod B C)) (.comp (.snd B C) (.snd (.prod A C) (.prod B C)))) s))
        (.pair wit wit) := by
      have h1 : MorEq (.comp (.pair (.fst (.prod A C) (.prod B C))
          (.comp (.snd B C) (.snd (.prod A C) (.prod B C)))) rA)
          (.pair (.comp (.fst (.prod A C) B) (.fst (.prod (.prod A C) B) C)) (.snd (.prod (.prod A C) B) C)) :=
        .trans (.pairComp _ _ rA)
          (.pairCongr (.fstPair _ _)
            (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.sndPair _ _)) (.sndPair _ _))))
      have h2 : MorEq (.comp (.pair (.fst (.prod A C) (.prod B C))
          (.comp (.snd B C) (.snd (.prod A C) (.prod B C)))) s)
          (.pair (.fst (.prod A C) B) wit) :=
        .trans (.symm (.compAssoc _ _ _))
          (.trans (.compCongr h1 (.refl _))
            (.trans (.pairComp _ _ _)
              (.pairCongr
                (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR _)))
                (.sndPair _ _))))
      exact .trans (.compCongr (.refl _) h2) (.prodLPair _ _ (.snd A C))
    have hP : MorEq (.comp (.snd (.prod A C) (.prod B C)) s)
        (.pair (.snd (.prod A C) B) wit) :=
      .trans (.symm (.compAssoc _ _ _))
        (.trans (.compCongr (.sndPair _ _) (.refl _))
          (.trans (.pairComp _ _ _)
            (.pairCongr
              (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR _)))
              (.sndPair _ _))))
    let lhs := RPred.and (.pull (.prodL (.fst A C)) R) (.pull (.pair (.snd (.prod A C) B) wit) P)
    let body := RPred.and (liftRel R C) (.pull (.snd (.prod A C) (.prod B C)) P)
    let dStep : RelProof Γ lhs (.pull (.pair (.id Z) wit) (.pull rA body)) :=
      .trans
        (.andIntro
          (.trans
            (.andIntro
              (.trans (.andElimL _ _) (.trans (.pullMorEq hR.symm R)
                (.trans (.pullCompR _ (.prodL (.fst A C)) R) (.pullCompR s _ _))))
              (.trans (.topIntro _)
                (.trans (eqReflOf wit) (.trans (.pullMorEq hEqC.symm (.eq C))
                  (.trans (.pullCompR _ (.prodL (.snd A C)) (.eq C)) (.pullCompR s _ _))))))
            (.pullAndL s _ _))
          (.trans (.andElimR _ _) (.trans (.pullMorEq hP.symm P) (.pullCompR s (.snd _ _) P))))
        (.trans (.pullAndL s _ _) (.pullCompR (.pair (.id Z) wit) rA body))
    exact .trans (.existsMono (.trans dStep (.existsLift wit (.pull rA body))))
      (existsPairEquiv body).mpr

def relImgForall {Γ : RelTheory} {A B C : RType} {R : RPred (.prod A B)} (hR : IsFunRel Γ R)
    (P : RPred (.prod B C)) :
    RelEquiv Γ (relImg R (.forallFst P)) (.forallFst (relImg (liftRel R C) P)) where
  mp := by
    refine .forallIntro ?_
    refine .trans (.beckChevalleyExists (.fst A C) _)
      (.trans (.existsMono ?_) (relImgLiftRel R P).mpr)
    let m : RMor (.prod (.prod A C) B) (.prod B C) :=
      .pair (.snd (.prod A C) B) (.comp (.snd A C) (.fst (.prod A C) B))
    have hFstM : MorEq (.comp (.fst B C) m) (.comp (.snd A B) (.prodL (.fst A C))) :=
      .trans (.fstPair _ _) (.symm (.sndProdL (.fst A C)))
    exact .andIntro
      (.pullMono (.prodL (.fst A C)) (.andElimL _ _))
      (.trans (.pullMono (.prodL (.fst A C)) (.andElimR _ _))
        (.trans (.pullCompL (.prodL (.fst A C)) (.snd A B) (.forallFst P))
          (.trans (.pullMorEq hFstM.symm (.forallFst P))
            (.trans (.pullCompR m (.fst B C) (.forallFst P))
              (.pullMono m (.forallCounit P))))))
  mpr := by
    let Q := RPred.forallFst (relImg (liftRel R C) P)
    let hBody : RelProof Γ (.and R (.pull (.fst A B) Q)) (.pull (.snd A B) (.forallFst P)) := by
      refine .trans ?_ (.beckChevalleyForall (.snd A B) P)
      refine .forallIntro ?_
      let mAC : RMor (.prod (.prod A B) C) (.prod A C) :=
        .pair (.comp (.fst A B) (.fst (.prod A B) C)) (.snd (.prod A B) C)
      have hFstQ : MorEq (.comp (.fst A C) mAC) (.comp (.fst A B) (.fst (.prod A B) C)) :=
        .fstPair _ _
      let hQinst : RelProof Γ (.pull (.fst (.prod A B) C) (.and R (.pull (.fst A B) Q)))
          (.pull mAC (relImg (liftRel R C) P)) :=
        .trans (.pullMono _ (.andElimR _ _))
          (.trans (.pullCompL _ (.fst A B) Q)
            (.trans (.pullMorEq hFstQ.symm Q)
              (.trans (.pullCompR mAC (.fst A C) Q)
                (.pullMono mAC (.forallCounit _)))))
      let hRorig : RelProof Γ (.pull (.fst (.prod A B) C) (.and R (.pull (.fst A B) Q)))
          (.pull (.fst (.prod A B) C) R) :=
        .pullMono _ (.andElimL _ _)
      let inner := RPred.and (.pull (.prodL (.fst A C)) R)
        (.pull (.pair (.snd (.prod A C) B) (.comp (.snd A C) (.fst (.prod A C) B))) P)
      let hEx : RelProof Γ (.pull (.fst (.prod A B) C) (.and R (.pull (.fst A B) Q)))
          (.existsFst (.and (.pull (.fst (.prod (.prod A B) C) B) (.pull (.fst (.prod A B) C) R))
            (.pull (.prodL mAC) inner))) :=
        .trans
          (.andIntro hRorig
            (.trans hQinst (.trans (.pullMono mAC (relImgLiftRel R P).mp) (.beckChevalleyExists mAC inner))))
          (existsAndR _ _).mp
      let W := RType.prod (.prod (.prod A B) C) B
      let aW : RMor W A := .comp (.fst A B) (.comp (.fst (.prod A B) C) (.fst (.prod (.prod A B) C) B))
      let b1 : RMor W B := .comp (.snd A B) (.comp (.fst (.prod A B) C) (.fst (.prod (.prod A B) C) B))
      let cW : RMor W C := .comp (.snd (.prod A B) C) (.fst (.prod (.prod A B) C) B)
      let b2 : RMor W B := .snd (.prod (.prod A B) C) B
      have hR1 : MorEq (.comp (.fst (.prod A B) C) (.fst (.prod (.prod A B) C) B)) (.pair aW b1) :=
        .symm (.trans (.symm (.pairComp (.fst A B) (.snd A B) _))
          (.trans (.compCongr (.pairEta A B) (.refl _)) (.compIdL _)))
      have hR2 : MorEq (.comp (.prodL (.fst A C)) (.prodL mAC)) (.pair aW b2) :=
        .trans (.prodLComp (.fst A C) mAC)
          (.pairCongr (.trans (.compCongr (.fstPair _ _) (.refl _)) (.compAssoc _ _ _)) (.refl _))
      have hP2 : MorEq (.comp (.pair (.snd (.prod A C) B) (.comp (.snd A C) (.fst (.prod A C) B)))
          (.prodL mAC)) (.pair b2 cW) :=
        .trans (.pairComp _ _ _)
          (.pairCongr (.sndProdL mAC)
            (.trans (.compAssoc _ _ _)
              (.trans (.compCongr (.refl _) (.fstProdL mAC))
                (.trans (.symm (.compAssoc _ _ _)) (.compCongr (.sndPair _ _) (.refl _))))))
      have hTarget : MorEq (.comp (.prodL (.snd A B)) (.fst (.prod (.prod A B) C) B)) (.pair b1 cW) :=
        .trans (.pairComp _ _ _) (.pairCongr (.compAssoc _ _ _) (.refl _))
      let dR1 : RelProof Γ
          (.and (.pull (.fst (.prod (.prod A B) C) B) (.pull (.fst (.prod A B) C) R))
            (.pull (.prodL mAC) inner)) (.pull (.pair aW b1) R) :=
        .trans (.andElimL _ _) (.trans (.pullCompL _ _ R) (.pullMorEq hR1 R))
      let dR2 : RelProof Γ
          (.and (.pull (.fst (.prod (.prod A B) C) B) (.pull (.fst (.prod A B) C) R))
            (.pull (.prodL mAC) inner)) (.pull (.pair aW b2) R) :=
        .trans (.andElimR _ _)
          (.trans (.pullMono _ (.andElimL _ _)) (.trans (.pullCompL _ _ R) (.pullMorEq hR2 R)))
      let dP2 : RelProof Γ
          (.and (.pull (.fst (.prod (.prod A B) C) B) (.pull (.fst (.prod A B) C) R))
            (.pull (.prodL mAC) inner)) (.pull (.pair b2 cW) P) :=
        .trans (.andElimR _ _)
          (.trans (.pullMono _ (.andElimR _ _)) (.trans (.pullCompL _ _ P) (.pullMorEq hP2 P)))
      let qP : RPred (.prod W B) := .pull (.pair (.snd W B) (.comp cW (.fst W B))) P
      have hq2 : MorEq (.comp (.pair (.snd W B) (.comp cW (.fst W B))) (.pair (.id W) b2)) (.pair b2 cW) :=
        .trans (.pairComp _ _ _)
          (.pairCongr (.sndPair _ _)
            (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR cW))))
      have hq1 : MorEq (.comp (.pair (.snd W B) (.comp cW (.fst W B))) (.pair (.id W) b1)) (.pair b1 cW) :=
        .trans (.pairComp _ _ _)
          (.pairCongr (.sndPair _ _)
            (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR cW))))
      let dEnd : RelProof Γ
          (.and (.pull (.fst (.prod (.prod A B) C) B) (.pull (.fst (.prod A B) C) R))
            (.pull (.prodL mAC) inner))
          (.pull (.fst (.prod (.prod A B) C) B) (.pull (.prodL (.snd A B)) P)) :=
        .trans
          (.andIntro (.trans (.andIntro dR1 dR2) (hR.funcAt aW b1 b2))
            (.trans dP2 (.trans (.pullMorEq hq2.symm P) (.pullCompR _ _ P))))
          (.trans (eqSubstOn b1 b2 qP)
            (.trans (.pullCompL _ _ P)
              (.trans (.pullMorEq (.trans hq1 hTarget.symm) P) (.pullCompR _ _ P))))
      exact .trans hEx (.existsIntro dEnd)
    exact .trans (.andIntro (.trans (.topIntro Q) hR.total) (.refl Q))
      (.trans (existsAndL R Q).mp (.existsMono (.andIntro (.andElimL _ _) hBody)))

def relImgGraph {Γ : RelTheory} {A B : RType} (m : RMor A B) (P : RPred B) :
    RelEquiv Γ (relImg (.graph m) P) (.pull m P) where
  mp := by
    have hEq : MorEq (.prodL m) (.pair (.comp m (.fst A B)) (.snd A B)) := .refl _
    exact .existsIntro
      (.trans
        (.andMono (.pullMorEq hEq (.eq B)) (.refl _))
        (.trans (eqSubstSimple (.comp m (.fst A B)) (.snd A B) P)
          (.pullCompR (.fst A B) m P)))
  mpr :=
    have hEq : MorEq (.comp (.prodL m) (.pair (.id A) m)) (.pair m m) :=
      .trans (.prodLPair (.id A) m m) (.pairCongr (.compIdR m) (.refl m))
    .trans
      (.andIntro
        (.trans (.topIntro _)
          (.trans (eqReflOf m)
            (.trans (.pullMorEq hEq.symm (.eq B)) (.pullCompR (.pair (.id A) m) (.prodL m) (.eq B)))))
        (.trans (.pullMorEq (.symm (.sndPair (.id A) m)) P)
          (.pullCompR (.pair (.id A) m) (.snd A B) P)))
      (.trans (.pullAndL (.pair (.id A) m) _ _) (.existsLift m _))

def relImgComp {Γ : RelTheory} {A B C : RType}
    (R : RPred (.prod A B)) (S : RPred (.prod B C)) (P : RPred C) :
    RelEquiv Γ (relImg R (relImg S P)) (relImg (.relComp R S) P) where
  mp := by
    let step1 : RelProof Γ (.and R (.pull (.snd A B) (relImg S P)))
        (.existsFst (.and (.pull (.fst (.prod A B) C) R)
          (.pull (.prodL (.snd A B)) (.and S (.pull (.snd B C) P))))) :=
      .trans (.andMono (.refl R) (.beckChevalleyExists (.snd A B) _))
        (existsAndR R _).mp
    have hCL : MorEq (.comp (.compLeft A B C) (.swapLast A C B)) (.fst (.prod A B) C) := by
      let s := RMor.swapLast A C B
      have hf : MorEq (.comp (.fst (.prod A C) B) s)
          (.pair (.comp (.fst A B) (.fst (.prod A B) C)) (.snd (.prod A B) C)) := .fstPair _ _
      have hs : MorEq (.comp (.snd (.prod A C) B) s)
          (.comp (.snd A B) (.fst (.prod A B) C)) := .sndPair _ _
      exact .trans (.pairComp _ _ s)
        (.trans (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) hf) (.fstPair _ _))) hs)
          (.trans (.symm (.pairComp (.fst A B) (.snd A B) (.fst (.prod A B) C)))
            (.trans (.compCongr (.pairEta A B) (.refl _)) (.compIdL _))))
    have hCR : MorEq (.comp (.compRight A B C) (.swapLast A C B)) (.prodL (.snd A B)) := by
      let s := RMor.swapLast A C B
      have hf : MorEq (.comp (.fst (.prod A C) B) s)
          (.pair (.comp (.fst A B) (.fst (.prod A B) C)) (.snd (.prod A B) C)) := .fstPair _ _
      have hs : MorEq (.comp (.snd (.prod A C) B) s)
          (.comp (.snd A B) (.fst (.prod A B) C)) := .sndPair _ _
      refine .trans (.pairComp _ _ s) (.pairCongr hs ?_)
      exact .trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) hf) (.sndPair _ _))
    have hP : MorEq (.comp (.snd A C) (.comp (.fst (.prod A C) B) (.swapLast A C B)))
        (.comp (.snd B C) (.prodL (.snd A B))) :=
      .trans (.compCongr (.refl _) (.fstPair _ _))
        (.trans (.sndPair _ _) (.symm (.sndProdL (.snd A B))))
    let innerTarget := RPred.and
      (.and (.pull (.compLeft A B C) R) (.pull (.compRight A B C) S))
      (.pull (.fst (.prod A C) B) (.pull (.snd A C) P))
    let dBody : RelProof Γ
        (.and (.pull (.fst (.prod A B) C) R)
          (.pull (.prodL (.snd A B)) (.and S (.pull (.snd B C) P))))
        (.pull (.swapLast A C B) innerTarget) :=
      .trans
        (.andIntro
          (.trans
            (.andIntro
              (.trans (.andElimL _ _) (.trans (.pullMorEq hCL.symm R) (.pullCompR _ _ R)))
              (.trans (.andElimR _ _)
                (.trans (.pullMono _ (.andElimL S _))
                  (.trans (.pullMorEq hCR.symm S) (.pullCompR _ _ S)))))
            (.pullAndL (.swapLast A C B) _ _))
          (.trans (.andElimR _ _)
            (.trans (.pullMono _ (.andElimR S _))
              (.trans (.pullCompL _ (.snd B C) P)
                (.trans (.pullMorEq hP.symm P)
                  (.trans (.pullCompR _ (.snd A C) P)
                    (.pullCompR (.swapLast A C B) (.fst (.prod A C) B) _)))))))
        (.pullAndL (.swapLast A C B) _ _)
    exact .trans (.existsMono (.trans step1 (.existsMono dBody)))
      (.trans (existsSwap innerTarget).mpr
        (.existsMono (existsAndL _ _).mpr))
  mpr := by
    let inner := RPred.and (.and (.pull (.compLeft A B C) R) (.pull (.compRight A B C) S))
      (.pull (.fst (.prod A C) B) (.pull (.snd A C) P))
    have hCL : MorEq (.comp (.compLeft A B C) (.swapLast A C B)) (.fst (.prod A B) C) := by
      let s := RMor.swapLast A C B
      have hf : MorEq (.comp (.fst (.prod A C) B) s)
          (.pair (.comp (.fst A B) (.fst (.prod A B) C)) (.snd (.prod A B) C)) := .fstPair _ _
      have hs : MorEq (.comp (.snd (.prod A C) B) s)
          (.comp (.snd A B) (.fst (.prod A B) C)) := .sndPair _ _
      exact .trans (.pairComp _ _ s)
        (.trans (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) hf) (.fstPair _ _))) hs)
          (.trans (.symm (.pairComp (.fst A B) (.snd A B) (.fst (.prod A B) C)))
            (.trans (.compCongr (.pairEta A B) (.refl _)) (.compIdL _))))
    have hCR : MorEq (.comp (.compRight A B C) (.swapLast A C B)) (.prodL (.snd A B)) := by
      let s := RMor.swapLast A C B
      have hf : MorEq (.comp (.fst (.prod A C) B) s)
          (.pair (.comp (.fst A B) (.fst (.prod A B) C)) (.snd (.prod A B) C)) := .fstPair _ _
      have hs : MorEq (.comp (.snd (.prod A C) B) s)
          (.comp (.snd A B) (.fst (.prod A B) C)) := .sndPair _ _
      refine .trans (.pairComp _ _ s) (.pairCongr hs ?_)
      exact .trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) hf) (.sndPair _ _))
    have hP : MorEq (.comp (.snd A C) (.comp (.fst (.prod A C) B) (.swapLast A C B)))
        (.comp (.snd B C) (.prodL (.snd A B))) :=
      .trans (.compCongr (.refl _) (.fstPair _ _))
        (.trans (.sndPair _ _) (.symm (.sndProdL (.snd A B))))
    let dBody : RelProof Γ (.pull (.swapLast A C B) inner)
        (.and (.pull (.fst (.prod A B) C) R)
          (.pull (.prodL (.snd A B)) (.and S (.pull (.snd B C) P)))) :=
      .andIntro
        (.trans (.pullMono _ (.trans (.andElimL _ _) (.andElimL _ _)))
          (.trans (.pullCompL _ _ R) (.pullMorEq hCL R)))
        (.trans
          (.andIntro
            (.trans (.pullMono _ (.trans (.andElimL _ _) (.andElimR _ _)))
              (.trans (.pullCompL _ _ S) (.pullMorEq hCR S)))
            (.trans (.pullMono _ (.andElimR _ _))
              (.trans (.pullCompL _ _ _)
                (.trans (.pullCompL _ (.snd A C) P)
                  (.trans (.pullMorEq hP P) (.pullCompR (.prodL (.snd A B)) (.snd B C) P))))))
          (.pullAndL (.prodL (.snd A B)) _ _))
    exact .trans (.existsMono (existsAndL _ _).mp)
      (.trans (existsSwap inner).mp
        (.existsMono
          (.trans (.existsMono dBody)
            (.trans (existsAndR R _).mpr
              (.andMono (.refl R) (.beckChevalleyExistsL (.snd A B) _))))))

/-- Associativity of relational composition `(R ; S) ; T ↔ R ; (S ; T)`. -/
def relCompAssoc {Γ : RelTheory} {A B C D : RType}
    (R : RPred (.prod A B)) (S : RPred (.prod B C)) (T : RPred (.prod C D)) :
    RelEquiv Γ (.relComp (.relComp R S) T) (.relComp R (.relComp S T)) where
  mp := by
    let X := RType.prod A D
    let innerRS := RPred.and (.pull (.compLeft A B C) R) (.pull (.compRight A B C) S)
    -- `∃ c, (∃ b, R(a, b) ∧ S(b, c)) ∧ T(c, d)` → `∃ b, R(a, b) ∧ (∃ c, S(b, c) ∧ T(c, d))`
    let step1 : RelProof Γ (.and (.pull (.compLeft A C D) (.existsFst innerRS)) (.pull (.compRight A C D) T))
        (.existsFst (.and (.pull (.prodL (.compLeft A C D)) innerRS)
          (.pull (.fst (.prod X C) B) (.pull (.compRight A C D) T)))) :=
      .trans (.andMono (.beckChevalleyExists (.compLeft A C D) innerRS) (.refl _))
        (existsAndL _ _).mp
    let sl := RMor.swapLast X C B
    let innerST := RPred.and (.pull (.compLeft B C D) S) (.pull (.compRight B C D) T)
    let targetBody := RPred.and (.pull (.compLeft A B D) R) (.pull (.compRight A B D) (.existsFst innerST))
    -- Map `((a, d), b), c` into `((a, d), c), b` via `sl`
    let Y := RType.prod (.prod X B) C
    let mLeft : RMor Y (.prod (.prod A C) B) := .comp (.prodL (.compLeft A C D)) sl
    let mRight : RMor Y (.prod C D) := .comp (.compRight A C D) (.comp (.fst (.prod X C) B) sl)
    let aY : RMor Y A := .comp (.fst A D) (.comp (.fst X B) (.fst (.prod X B) C))
    let dY : RMor Y D := .comp (.snd A D) (.comp (.fst X B) (.fst (.prod X B) C))
    let bY : RMor Y B := .comp (.snd X B) (.fst (.prod X B) C)
    let cY : RMor Y C := .snd (.prod X B) C
    have hFstSl : MorEq (.comp (.fst (.prod X C) B) sl)
        (.pair (.comp (.fst X B) (.fst (.prod X B) C)) cY) := .fstPair _ _
    have hSndSl : MorEq (.comp (.snd (.prod X C) B) sl) bY := .sndPair _ _
    have hCL_sl : MorEq (.comp (.compLeft A C D) (.comp (.fst (.prod X C) B) sl)) (.pair aY cY) :=
      .trans (.pairComp _ _ _)
        (.pairCongr
          (.trans (.compAssoc _ _ _)
            (.compCongr (.refl (.fst A D))
              (.trans (.compCongr (.refl (.fst X C)) hFstSl) (.fstPair _ _))))
          (.trans (.compCongr (.refl (.snd X C)) hFstSl) (.sndPair _ _)))
    have hR : MorEq (.comp (.compLeft A B C) mLeft) (.comp (.compLeft A B D) (.fst (.prod X B) C)) := by
      have hf : MorEq (.comp (.fst (.prod A C) B) mLeft) (.pair aY cY) :=
        .trans (.symm (.compAssoc _ _ _))
          (.trans (.compCongr (.fstProdL _) (.refl _))
            (.trans (.compAssoc _ _ _) hCL_sl))
      have hs : MorEq (.comp (.snd (.prod A C) B) mLeft) bY :=
        .trans (.symm (.compAssoc _ _ _)) (.trans (.compCongr (.sndProdL _) (.refl _)) hSndSl)
      exact .trans (.pairComp _ _ mLeft)
        (.trans (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) hf) (.fstPair _ _))) hs)
          (.symm (.trans (.pairComp _ _ _) (.pairCongr (.compAssoc _ _ _) (.refl _)))))
    have hS : MorEq (.comp (.compRight A B C) mLeft) (.pair bY cY) := by
      have hf : MorEq (.comp (.fst (.prod A C) B) mLeft) (.pair aY cY) :=
        .trans (.symm (.compAssoc _ _ _))
          (.trans (.compCongr (.fstProdL _) (.refl _))
            (.trans (.compAssoc _ _ _) hCL_sl))
      have hs : MorEq (.comp (.snd (.prod A C) B) mLeft) bY :=
        .trans (.symm (.compAssoc _ _ _)) (.trans (.compCongr (.sndProdL _) (.refl _)) hSndSl)
      exact .trans (.pairComp _ _ mLeft)
        (.pairCongr hs (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) hf) (.sndPair _ _))))
    have hT : MorEq mRight (.pair cY dY) :=
      .trans (.pairComp _ _ _)
        (.pairCongr
          (.trans (.compCongr (.refl (.snd X C)) hFstSl) (.sndPair _ _))
          (.trans (.compAssoc _ _ _)
            (.compCongr (.refl (.snd A D))
              (.trans (.compCongr (.refl (.fst X C)) hFstSl) (.fstPair _ _)))))
    let kST : RMor Y (.prod (.prod B D) C) := .prodL (.compRight A B D)
    have hST_S : MorEq (.comp (.compLeft B C D) kST) (.pair bY cY) := by
      have hf : MorEq (.comp (.fst (.prod B D) C) kST) (.pair bY dY) :=
        .trans (.fstProdL (.compRight A B D))
          (.trans (.pairComp _ _ _) (.pairCongr (.refl _) (.compAssoc _ _ _)))
      exact .trans (.pairComp _ _ kST)
        (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) hf) (.fstPair _ _)))
          (.sndProdL _))
    have hST_T : MorEq (.comp (.compRight B C D) kST) (.pair cY dY) := by
      have hf : MorEq (.comp (.fst (.prod B D) C) kST) (.pair bY dY) :=
        .trans (.fstProdL (.compRight A B D))
          (.trans (.pairComp _ _ _) (.pairCongr (.refl _) (.compAssoc _ _ _)))
      exact .trans (.pairComp _ _ kST)
        (.pairCongr (.sndProdL _)
          (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) hf) (.sndPair _ _))))
    let src := RPred.and (.pull (.prodL (.compLeft A C D)) innerRS)
      (.pull (.fst (.prod X C) B) (.pull (.compRight A C D) T))
    let dR : RelProof Γ (.pull sl src) (.pull (.fst (.prod X B) C) (.pull (.compLeft A B D) R)) :=
      .trans (.pullMono sl (.andElimL _ _))
        (.trans (.pullCompL sl _ innerRS)
          (.trans (.pullMono mLeft (.andElimL _ _))
            (.trans (.pullCompL mLeft _ R)
              (.trans (.pullMorEq hR R) (.pullCompR (.fst (.prod X B) C) (.compLeft A B D) R)))))
    let dST : RelProof Γ (.pull sl src) (.pull kST innerST) :=
      .trans
        (.andIntro
          (.trans (.pullMono sl (.andElimL _ _))
            (.trans (.pullCompL sl _ innerRS)
              (.trans (.pullMono mLeft (.andElimR _ _))
                (.trans (.pullCompL mLeft _ S)
                  (.trans (.pullMorEq (.trans hS hST_S.symm) S) (.pullCompR kST _ S))))))
          (.trans (.pullMono sl (.andElimR _ _))
            (.trans (.pullCompL sl _ _)
              (.trans (.pullCompL _ (.compRight A C D) T)
                (.trans (.pullMorEq (.trans hT hST_T.symm) T) (.pullCompR kST _ T))))))
        (.pullAndL kST _ _)
    exact .trans (.existsMono step1)
      (.trans (existsSwap src).mp
        (.existsMono
          (.trans (.existsMono (.andIntro dR dST))
            (.trans (existsAndR _ _).mpr
              (.andMono (.refl _) (.beckChevalleyExistsL (.compRight A B D) innerST))))))
  mpr := by
    let X := RType.prod A D
    let innerST := RPred.and (.pull (.compLeft B C D) S) (.pull (.compRight B C D) T)
    let step1 : RelProof Γ (.and (.pull (.compLeft A B D) R) (.pull (.compRight A B D) (.existsFst innerST)))
        (.existsFst (.and (.pull (.fst (.prod X B) C) (.pull (.compLeft A B D) R))
          (.pull (.prodL (.compRight A B D)) innerST))) :=
      .trans (.andMono (.refl _) (.beckChevalleyExists (.compRight A B D) innerST))
        (existsAndR _ _).mp
    let sl := RMor.swapLast X B C
    let Y := RType.prod (.prod X C) B
    let aY : RMor Y A := .comp (.fst A D) (.comp (.fst X C) (.fst (.prod X C) B))
    let dY : RMor Y D := .comp (.snd A D) (.comp (.fst X C) (.fst (.prod X C) B))
    let cY : RMor Y C := .comp (.snd X C) (.fst (.prod X C) B)
    let bY : RMor Y B := .snd (.prod X C) B
    have hFstSl : MorEq (.comp (.fst (.prod X B) C) sl)
        (.pair (.comp (.fst X C) (.fst (.prod X C) B)) bY) := .fstPair _ _
    have hSndSl : MorEq (.comp (.snd (.prod X B) C) sl) cY := .sndPair _ _
    let mLeft : RMor Y (.prod A B) := .comp (.compLeft A B D) (.comp (.fst (.prod X B) C) sl)
    let mRight : RMor Y (.prod (.prod B D) C) := .comp (.prodL (.compRight A B D)) sl
    have hCR_sl : MorEq (.comp (.compRight A B D) (.comp (.fst (.prod X B) C) sl)) (.pair bY dY) :=
      .trans (.pairComp _ _ _)
        (.pairCongr
          (.trans (.compCongr (.refl (.snd X B)) hFstSl) (.sndPair _ _))
          (.trans (.compAssoc _ _ _)
            (.compCongr (.refl (.snd A D))
              (.trans (.compCongr (.refl (.fst X B)) hFstSl) (.fstPair _ _)))))
    have hR : MorEq mLeft (.pair aY bY) :=
      .trans (.pairComp _ _ _)
        (.pairCongr
          (.trans (.compAssoc _ _ _)
            (.compCongr (.refl (.fst A D))
              (.trans (.compCongr (.refl (.fst X B)) hFstSl) (.fstPair _ _))))
          (.trans (.compCongr (.refl (.snd X B)) hFstSl) (.sndPair _ _)))
    have hS : MorEq (.comp (.compLeft B C D) mRight) (.pair bY cY) := by
      have hf : MorEq (.comp (.fst (.prod B D) C) mRight) (.pair bY dY) :=
        .trans (.symm (.compAssoc _ _ _))
          (.trans (.compCongr (.fstProdL _) (.refl _)) (.trans (.compAssoc _ _ _) hCR_sl))
      have hs : MorEq (.comp (.snd (.prod B D) C) mRight) cY :=
        .trans (.symm (.compAssoc _ _ _)) (.trans (.compCongr (.sndProdL _) (.refl _)) hSndSl)
      exact .trans (.pairComp _ _ mRight)
        (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) hf) (.fstPair _ _))) hs)
    have hT : MorEq (.comp (.compRight B C D) mRight) (.comp (.compRight A C D) (.fst (.prod X C) B)) := by
      have hf : MorEq (.comp (.fst (.prod B D) C) mRight) (.pair bY dY) :=
        .trans (.symm (.compAssoc _ _ _))
          (.trans (.compCongr (.fstProdL _) (.refl _)) (.trans (.compAssoc _ _ _) hCR_sl))
      have hs : MorEq (.comp (.snd (.prod B D) C) mRight) cY :=
        .trans (.symm (.compAssoc _ _ _)) (.trans (.compCongr (.sndProdL _) (.refl _)) hSndSl)
      exact .trans (.pairComp _ _ mRight)
        (.trans (.pairCongr hs (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) hf) (.sndPair _ _))))
          (.symm (.trans (.pairComp _ _ _) (.pairCongr (.refl _) (.compAssoc _ _ _)))))
    let kRS : RMor Y (.prod (.prod A C) B) := .prodL (.compLeft A C D)
    have hRS_R : MorEq (.comp (.compLeft A B C) kRS) (.pair aY bY) := by
      have hf : MorEq (.comp (.fst (.prod A C) B) kRS) (.pair aY cY) :=
        .trans (.fstProdL (.compLeft A C D))
          (.trans (.pairComp _ _ _) (.pairCongr (.compAssoc _ _ _) (.refl _)))
      exact .trans (.pairComp _ _ kRS)
        (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) hf) (.fstPair _ _)))
          (.sndProdL _))
    have hRS_S : MorEq (.comp (.compRight A B C) kRS) (.pair bY cY) := by
      have hf : MorEq (.comp (.fst (.prod A C) B) kRS) (.pair aY cY) :=
        .trans (.fstProdL (.compLeft A C D))
          (.trans (.pairComp _ _ _) (.pairCongr (.compAssoc _ _ _) (.refl _)))
      exact .trans (.pairComp _ _ kRS)
        (.pairCongr (.sndProdL _)
          (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) hf) (.sndPair _ _))))
    let innerRS := RPred.and (.pull (.compLeft A B C) R) (.pull (.compRight A B C) S)
    let src := RPred.and (.pull (.fst (.prod X B) C) (.pull (.compLeft A B D) R))
      (.pull (.prodL (.compRight A B D)) innerST)
    let dRS : RelProof Γ (.pull sl src) (.pull kRS innerRS) :=
      .trans
        (.andIntro
          (.trans (.pullMono sl (.andElimL _ _))
            (.trans (.pullCompL sl _ _)
              (.trans (.pullCompL _ (.compLeft A B D) R)
                (.trans (.pullMorEq (.trans hR hRS_R.symm) R) (.pullCompR kRS _ R)))))
          (.trans (.pullMono sl (.andElimR _ _))
            (.trans (.pullCompL sl _ innerST)
              (.trans (.pullMono mRight (.andElimL _ _))
                (.trans (.pullCompL mRight _ S)
                  (.trans (.pullMorEq (.trans hS hRS_S.symm) S) (.pullCompR kRS _ S)))))))
        (.pullAndL kRS _ _)
    let dT : RelProof Γ (.pull sl src) (.pull (.fst (.prod X C) B) (.pull (.compRight A C D) T)) :=
      .trans (.pullMono sl (.andElimR _ _))
        (.trans (.pullCompL sl _ innerST)
          (.trans (.pullMono mRight (.andElimR _ _))
            (.trans (.pullCompL mRight _ T)
              (.trans (.pullMorEq hT T) (.pullCompR (.fst (.prod X C) B) (.compRight A C D) T)))))
    exact .trans (.existsMono step1)
      (.trans (existsSwap src).mp
        (.existsMono
          (.trans (.existsMono (.andIntro dRS dT))
            (.trans (existsAndL _ _).mpr
              (.andMono (.beckChevalleyExistsL (.compLeft A C D) innerRS) (.refl _))))))

/-- Distributivity of a functional relation over `pairRel`:
`R ; pairRel S₁ S₂ ↔ pairRel (R ; S₁) (R ; S₂)`. -/
def relCompPairRel {Γ : RelTheory} {A B C D : RType}
    {R : RPred (.prod A B)} (hR : IsFunRel Γ R)
    (S₁ : RPred (.prod B C)) (S₂ : RPred (.prod B D)) :
    RelEquiv Γ (.relComp R (pairRel S₁ S₂)) (pairRel (.relComp R S₁) (.relComp R S₂)) where
  mp := by
    let pL : RMor (.prod A (.prod C D)) (.prod A C) :=
      .pair (.fst A (.prod C D)) (.comp (.fst C D) (.snd A (.prod C D)))
    let pR : RMor (.prod A (.prod C D)) (.prod A D) :=
      .pair (.fst A (.prod C D)) (.comp (.snd C D) (.snd A (.prod C D)))
    let X := RType.prod (.prod A (.prod C D)) B
    have hL1 : MorEq (.comp (.compLeft A B C) (.prodL pL)) (.compLeft A B (.prod C D)) :=
      .trans (.pairComp _ _ _)
        (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstProdL pL))
            (.trans (.symm (.compAssoc _ _ _)) (.compCongr (.fstPair _ _) (.refl _)))))
          (.sndProdL pL))
    have hL2 : MorEq (.comp (.compRight A B C) (.prodL pL))
        (.comp (.pair (.fst B (.prod C D)) (.comp (.fst C D) (.snd B (.prod C D))))
          (.compRight A B (.prod C D))) := by
      have hf : MorEq (.comp (.fst (.prod A C) B) (.prodL pL))
          (.comp pL (.fst (.prod A (.prod C D)) B)) := .fstProdL pL
      refine .trans (.pairComp _ _ _) (.symm (.trans (.pairComp _ _ _) (.pairCongr ?_ ?_)))
      · exact .trans (.fstPair _ _) (.symm (.sndProdL pL))
      · refine .trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.sndPair _ _)) ?_)
        refine .symm (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) hf) ?_))
        exact .trans (.symm (.compAssoc _ _ _))
          (.trans (.compCongr (.sndPair _ _) (.refl _)) (.compAssoc _ _ _))
    have hR1 : MorEq (.comp (.compLeft A B D) (.prodL pR)) (.compLeft A B (.prod C D)) :=
      .trans (.pairComp _ _ _)
        (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstProdL pR))
            (.trans (.symm (.compAssoc _ _ _)) (.compCongr (.fstPair _ _) (.refl _)))))
          (.sndProdL pR))
    have hR2 : MorEq (.comp (.compRight A B D) (.prodL pR))
        (.comp (.pair (.fst B (.prod C D)) (.comp (.snd C D) (.snd B (.prod C D))))
          (.compRight A B (.prod C D))) := by
      have hf : MorEq (.comp (.fst (.prod A D) B) (.prodL pR))
          (.comp pR (.fst (.prod A (.prod C D)) B)) := .fstProdL pR
      refine .trans (.pairComp _ _ _) (.symm (.trans (.pairComp _ _ _) (.pairCongr ?_ ?_)))
      · exact .trans (.fstPair _ _) (.symm (.sndProdL pR))
      · refine .trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.sndPair _ _)) ?_)
        refine .symm (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) hf) ?_))
        exact .trans (.symm (.compAssoc _ _ _))
          (.trans (.compCongr (.sndPair _ _) (.refl _)) (.compAssoc _ _ _))
    let dL : RelProof Γ (.relComp R (pairRel S₁ S₂)) (.pull pL (.relComp R S₁)) :=
      .trans
        (.existsMono
          (.trans
            (.andIntro
              (.trans (.andElimL _ _) (.trans (.pullMorEq hL1.symm R) (.pullCompR (.prodL pL) _ R)))
              (.trans (.andElimR _ _)
                (.trans (.pullMono _ (.andElimL _ _))
                  (.trans (.pullCompL _ _ S₁)
                    (.trans (.pullMorEq hL2.symm S₁) (.pullCompR (.prodL pL) _ S₁))))))
            (.pullAndL (.prodL pL) _ _)))
        (.beckChevalleyExistsL pL _)
    let dR : RelProof Γ (.relComp R (pairRel S₁ S₂)) (.pull pR (.relComp R S₂)) :=
      .trans
        (.existsMono
          (.trans
            (.andIntro
              (.trans (.andElimL _ _) (.trans (.pullMorEq hR1.symm R) (.pullCompR (.prodL pR) _ R)))
              (.trans (.andElimR _ _)
                (.trans (.pullMono _ (.andElimR _ _))
                  (.trans (.pullCompL _ _ S₂)
                    (.trans (.pullMorEq hR2.symm S₂) (.pullCompR (.prodL pR) _ S₂))))))
            (.pullAndL (.prodL pR) _ _)))
        (.beckChevalleyExistsL pR _)
    exact .andIntro dL dR
  mpr := by
    let pL : RMor (.prod A (.prod C D)) (.prod A C) :=
      .pair (.fst A (.prod C D)) (.comp (.fst C D) (.snd A (.prod C D)))
    let pR : RMor (.prod A (.prod C D)) (.prod A D) :=
      .pair (.fst A (.prod C D)) (.comp (.snd C D) (.snd A (.prod C D)))
    let bodyL := RPred.and (.pull (.compLeft A B C) R) (.pull (.compRight A B C) S₁)
    let bodyR := RPred.and (.pull (.compLeft A B D) R) (.pull (.compRight A B D) S₂)
    let X := RType.prod A (.prod C D)
    let Y := RType.prod (.prod X B) B
    let aY : RMor Y A := .comp (.fst A (.prod C D)) (.comp (.fst X B) (.fst (.prod X B) B))
    let cY : RMor Y C := .comp (.fst C D) (.comp (.snd A (.prod C D)) (.comp (.fst X B) (.fst (.prod X B) B)))
    let dY : RMor Y D := .comp (.snd C D) (.comp (.snd A (.prod C D)) (.comp (.fst X B) (.fst (.prod X B) B)))
    let b1 : RMor Y B := .comp (.snd X B) (.fst (.prod X B) B)
    let b2 : RMor Y B := .snd (.prod X B) B
    let m1 : RMor Y (.prod (.prod A C) B) := .comp (.prodL pL) (.fst (.prod X B) B)
    let m2 : RMor Y (.prod (.prod A D) B) := .comp (.prodL pR) (.prodL (.fst X B))
    have hR1 : MorEq (.comp (.compLeft A B C) m1) (.pair aY b1) := by
      have hf : MorEq (.comp (.fst (.prod A C) B) m1) (.comp pL (.comp (.fst X B) (.fst (.prod X B) B))) :=
        .trans (.symm (.compAssoc _ _ _)) (.trans (.compCongr (.fstProdL pL) (.refl _)) (.compAssoc _ _ _))
      have hs : MorEq (.comp (.snd (.prod A C) B) m1) b1 :=
        .trans (.symm (.compAssoc _ _ _)) (.compCongr (.sndProdL pL) (.refl _))
      exact .trans (.pairComp _ _ m1)
        (.pairCongr
          (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) hf)
            (.trans (.symm (.compAssoc _ _ _)) (.compCongr (.fstPair _ _) (.refl _))))) hs)
    have hS1 : MorEq (.comp (.compRight A B C) m1) (.pair b1 cY) := by
      have hf : MorEq (.comp (.fst (.prod A C) B) m1) (.comp pL (.comp (.fst X B) (.fst (.prod X B) B))) :=
        .trans (.symm (.compAssoc _ _ _)) (.trans (.compCongr (.fstProdL pL) (.refl _)) (.compAssoc _ _ _))
      have hs : MorEq (.comp (.snd (.prod A C) B) m1) b1 :=
        .trans (.symm (.compAssoc _ _ _)) (.compCongr (.sndProdL pL) (.refl _))
      exact .trans (.pairComp _ _ m1)
        (.pairCongr hs
          (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) hf)
            (.trans (.symm (.compAssoc _ _ _)) (.trans (.compCongr (.sndPair _ _) (.refl _)) (.compAssoc _ _ _))))))
    have hR2 : MorEq (.comp (.compLeft A B D) m2) (.pair aY b2) := by
      have hf : MorEq (.comp (.fst (.prod A D) B) m2) (.comp pR (.comp (.fst X B) (.fst (.prod X B) B))) :=
        .trans (.symm (.compAssoc _ _ _))
          (.trans (.compCongr (.fstProdL pR) (.refl _))
            (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.fstProdL _))))
      have hs : MorEq (.comp (.snd (.prod A D) B) m2) b2 :=
        .trans (.symm (.compAssoc _ _ _)) (.trans (.compCongr (.sndProdL pR) (.refl _)) (.sndProdL _))
      exact .trans (.pairComp _ _ m2)
        (.pairCongr
          (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) hf)
            (.trans (.symm (.compAssoc _ _ _)) (.compCongr (.fstPair _ _) (.refl _))))) hs)
    have hS2 : MorEq (.comp (.compRight A B D) m2) (.pair b2 dY) := by
      have hf : MorEq (.comp (.fst (.prod A D) B) m2) (.comp pR (.comp (.fst X B) (.fst (.prod X B) B))) :=
        .trans (.symm (.compAssoc _ _ _))
          (.trans (.compCongr (.fstProdL pR) (.refl _))
            (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.fstProdL _))))
      have hs : MorEq (.comp (.snd (.prod A D) B) m2) b2 :=
        .trans (.symm (.compAssoc _ _ _)) (.trans (.compCongr (.sndProdL pR) (.refl _)) (.sndProdL _))
      exact .trans (.pairComp _ _ m2)
        (.pairCongr hs
          (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) hf)
            (.trans (.symm (.compAssoc _ _ _)) (.trans (.compCongr (.sndPair _ _) (.refl _)) (.compAssoc _ _ _))))))
    let P1 := RPred.pull (.fst (.prod X B) B) (.pull (.prodL pL) bodyL)
    let P2 := RPred.pull (.prodL (.fst X B)) (.pull (.prodL pR) bodyR)
    let dR1 : RelProof Γ (.and P1 P2) (.pull (.pair aY b1) R) :=
      .trans (.andElimL P1 P2)
        (.trans (.pullCompL _ _ bodyL)
          (.trans (.pullMono m1 (.andElimL _ _)) (.trans (.pullCompL m1 _ R) (.pullMorEq hR1 R))))
    let dS1 : RelProof Γ (.and P1 P2) (.pull (.pair b1 cY) S₁) :=
      .trans (.andElimL P1 P2)
        (.trans (.pullCompL _ _ bodyL)
          (.trans (.pullMono m1 (.andElimR _ _)) (.trans (.pullCompL m1 _ S₁) (.pullMorEq hS1 S₁))))
    let dR2 : RelProof Γ (.and P1 P2) (.pull (.pair aY b2) R) :=
      .trans (.andElimR P1 P2)
        (.trans (.pullCompL _ _ bodyR)
          (.trans (.pullMono m2 (.andElimL _ _)) (.trans (.pullCompL m2 _ R) (.pullMorEq hR2 R))))
    let dS2 : RelProof Γ (.and P1 P2) (.pull (.pair b2 dY) S₂) :=
      .trans (.andElimR P1 P2)
        (.trans (.pullCompL _ _ bodyR)
          (.trans (.pullMono m2 (.andElimR _ _)) (.trans (.pullCompL m2 _ S₂) (.pullMorEq hS2 S₂))))
    let qS2 : RPred (.prod Y B) := .pull (.pair (.snd Y B) (.comp dY (.fst Y B))) S₂
    have hq2 : MorEq (.comp (.pair (.snd Y B) (.comp dY (.fst Y B))) (.pair (.id Y) b2)) (.pair b2 dY) :=
      .trans (.pairComp _ _ _)
        (.pairCongr (.sndPair _ _)
          (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR dY))))
    have hq1 : MorEq (.comp (.pair (.snd Y B) (.comp dY (.fst Y B))) (.pair (.id Y) b1)) (.pair b1 dY) :=
      .trans (.pairComp _ _ _)
        (.pairCongr (.sndPair _ _)
          (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR dY))))
    let dS2' : RelProof Γ (.and P1 P2) (.pull (.pair b1 dY) S₂) :=
      .trans
        (.andIntro (.trans (.andIntro dR1 dR2) (hR.funcAt aY b1 b2))
          (.trans dS2 (.trans (.pullMorEq hq2.symm S₂) (.pullCompR _ _ S₂))))
        (.trans (eqSubstOn b1 b2 qS2) (.trans (.pullCompL _ _ S₂) (.pullMorEq hq1 S₂)))
    let kTarget : RMor Y (.prod X B) := .fst (.prod X B) B
    have htR : MorEq (.comp (.compLeft A B (.prod C D)) kTarget) (.pair aY b1) :=
      .trans (.pairComp _ _ _) (.pairCongr (.compAssoc _ _ _) (.refl _))
    have htS1 : MorEq (.comp (.pair (.fst B (.prod C D)) (.comp (.fst C D) (.snd B (.prod C D))))
        (.comp (.compRight A B (.prod C D)) kTarget)) (.pair b1 cY) :=
      .trans (.pairComp _ _ _)
        (.pairCongr
          (.trans (.symm (.compAssoc _ _ _)) (.trans (.compCongr (.fstPair _ _) (.refl _)) (.refl _)))
          (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _)
            (.trans (.symm (.compAssoc _ _ _)) (.trans (.compCongr (.sndPair _ _) (.refl _)) (.compAssoc _ _ _))))
            (.refl _))))
    have htS2 : MorEq (.comp (.pair (.fst B (.prod C D)) (.comp (.snd C D) (.snd B (.prod C D))))
        (.comp (.compRight A B (.prod C D)) kTarget)) (.pair b1 dY) :=
      .trans (.pairComp _ _ _)
        (.pairCongr
          (.trans (.symm (.compAssoc _ _ _)) (.trans (.compCongr (.fstPair _ _) (.refl _)) (.refl _)))
          (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _)
            (.trans (.symm (.compAssoc _ _ _)) (.trans (.compCongr (.sndPair _ _) (.refl _)) (.compAssoc _ _ _))))
            (.refl _))))
    let dOut : RelProof Γ (.and P1 P2)
        (.pull kTarget (.and (.pull (.compLeft A B (.prod C D)) R)
          (.pull (.compRight A B (.prod C D)) (pairRel S₁ S₂)))) :=
      .trans
        (.andIntro
          (.trans dR1 (.trans (.pullMorEq htR.symm R) (.pullCompR kTarget _ R)))
          (.trans
            (.andIntro
              (.trans dS1 (.trans (.pullMorEq htS1.symm S₁) (.pullCompR _ _ S₁)))
              (.trans dS2' (.trans (.pullMorEq htS2.symm S₂) (.pullCompR _ _ S₂))))
            (.trans (.pullAndL _ _ _) (.pullCompR kTarget (.compRight A B (.prod C D)) (pairRel S₁ S₂)))))
        (.pullAndL kTarget _ _)
    exact .trans (.andMono (.beckChevalleyExists pL bodyL) (.beckChevalleyExists pR bodyR))
      (.trans (existsAndL _ _).mp
        (.existsMono
          (.trans (.andMono (.refl _) (.beckChevalleyExists (.fst X B) _))
            (.trans (existsAndR _ _).mp (.existsIntro dOut)))))

/-! ## Section 4: Ground arithmetic theory `paTheory`, model `paEnv`, and internal `+`/`*` proofs -/

def addSym : ℕ := 0
def mulSym : ℕ := 1

abbrev binOpTy : RType := .prod (.prod .nat .nat) .nat

def addRel : RPred binOpTy := .atom addSym binOpTy
def mulRel : RPred binOpTy := .atom mulSym binOpTy

def paZeroCase : RMor (.prod .nat .nat) binOpTy :=
  .pair (.pair (.fst .nat .nat) (.constNat (.prod .nat .nat) 0)) (.snd .nat .nat)

def paSuccCase : RMor binOpTy binOpTy :=
  .pair (.pair (.comp (.fst .nat .nat) (.fst (.prod .nat .nat) .nat))
               (.comp .succ (.comp (.snd .nat .nat) (.fst (.prod .nat .nat) .nat))))
        (.snd (.prod .nat .nat) .nat)

def addSuccRHS : RPred binOpTy :=
  .relComp addRel (.graph .succ)

def mulSuccRHS : RPred binOpTy :=
  .existsFst
    (.and
      (.pull (.compLeft (.prod .nat .nat) .nat .nat) mulRel)
      (.pull
        (.pair
          (.pair (.snd binOpTy .nat)
                 (.comp (.fst .nat .nat) (.comp (.fst (.prod .nat .nat) .nat) (.fst binOpTy .nat))))
          (.comp (.snd (.prod .nat .nat) .nat) (.fst binOpTy .nat)))
        addRel))

/-- Ground Peano + defining-equation theory for `+` and `*` (14 ground sequents total):
- 2 Peano structural certificates (`peanoTheory`: exhaustion + `ig` generation).
- 2 zero-constant certificates (`zero(0)` and `zero(n) → n = 0`).
- 2 successor constructor certificates (`succ(n) ≠ 0`, `succ(m) = succ(n) → m = n`).
- 4 defining sequents for `addRel` (`x + 0 = x`, `x + (k+1) = (x + k) + 1`).
- 4 defining sequents for `mulRel` (`x * 0 = 0`, `x * (k+1) = (x * k) + x`).
Neither totality nor functionality of `+`/`*` is assumed; both are proved internally! -/
def paTheory : RelTheory :=
  peanoTheory ++
  [ ⟨.nat, (.top .nat, .pull (.constNat .nat 0) .zero)⟩
  , ⟨.nat, (.zero, .pull (.pair (.id .nat) (.constNat .nat 0)) (.eq .nat))⟩
  , ⟨.nat, (.pull .succ .zero, .bot .nat)⟩
  , ⟨.prod .nat .nat,
      (.pull (.pair (.comp .succ (.fst .nat .nat)) (.comp .succ (.snd .nat .nat))) (.eq .nat),
       .eq .nat)⟩
  -- `addRel((x, 0), z) ↔ x = z`
  , ⟨.prod .nat .nat, (.pull paZeroCase addRel, .eq .nat)⟩
  , ⟨.prod .nat .nat, (.eq .nat, .pull paZeroCase addRel)⟩
  -- `addRel((x, k + 1), z) ↔ ∃ w, addRel((x, k), w) ∧ w + 1 = z`
  , ⟨binOpTy, (.pull paSuccCase addRel, addSuccRHS)⟩
  , ⟨binOpTy, (addSuccRHS, .pull paSuccCase addRel)⟩
  -- `mulRel((x, 0), z) ↔ z = 0`
  , ⟨.prod .nat .nat, (.pull paZeroCase mulRel, .pull (.snd .nat .nat) .zero)⟩
  , ⟨.prod .nat .nat, (.pull (.snd .nat .nat) .zero, .pull paZeroCase mulRel)⟩
  -- `mulRel((x, k + 1), z) ↔ ∃ w, mulRel((x, k), w) ∧ addRel((w, x), z)`
  , ⟨binOpTy, (.pull paSuccCase mulRel, mulSuccRHS)⟩
  , ⟨binOpTy, (mulSuccRHS, .pull paSuccCase mulRel)⟩
  ]

theorem paTheory_length : paTheory.length = 14 := rfl

def paAxExh : RelProof paTheory (.top .nat) (.or .zero (.existsFst .predRel)) :=
  .ax (by simp [paTheory, peanoTheory])

def paAxGen : RelProof paTheory (.top .nat) (.ig (.top .nat) .predRel) :=
  .ax (by simp [paTheory, peanoTheory])

def paAxZeroConst : RelProof paTheory (.top .nat) (.pull (.constNat .nat 0) .zero) :=
  .ax (by simp [paTheory])

def paAxZeroUniq :
    RelProof paTheory .zero (.pull (.pair (.id .nat) (.constNat .nat 0)) (.eq .nat)) :=
  .ax (by simp [paTheory])

def paAxSuccNeZero : RelProof paTheory (.pull .succ .zero) (.bot .nat) :=
  .ax (by simp [paTheory])

def paAxSuccInj :
    RelProof paTheory
      (.pull (.pair (.comp .succ (.fst .nat .nat)) (.comp .succ (.snd .nat .nat))) (.eq .nat))
      (.eq .nat) :=
  .ax (by simp [paTheory])

def paAxAddZeroL : RelProof paTheory (.pull paZeroCase addRel) (.eq .nat) :=
  .ax (by simp [paTheory])

def paAxAddZeroR : RelProof paTheory (.eq .nat) (.pull paZeroCase addRel) :=
  .ax (by simp [paTheory])

def paAxAddSuccL : RelProof paTheory (.pull paSuccCase addRel) addSuccRHS :=
  .ax (by simp [paTheory])

def paAxAddSuccR : RelProof paTheory addSuccRHS (.pull paSuccCase addRel) :=
  .ax (by simp [paTheory])

def paAxMulZeroL :
    RelProof paTheory (.pull paZeroCase mulRel) (.pull (.snd .nat .nat) .zero) :=
  .ax (by simp [paTheory])

def paAxMulZeroR :
    RelProof paTheory (.pull (.snd .nat .nat) .zero) (.pull paZeroCase mulRel) :=
  .ax (by simp [paTheory])

def paAxMulSuccL : RelProof paTheory (.pull paSuccCase mulRel) mulSuccRHS :=
  .ax (by simp [paTheory])

def paAxMulSuccR : RelProof paTheory mulSuccRHS (.pull paSuccCase mulRel) :=
  .ax (by simp [paTheory])

/-- Standard arithmetic model `paEnv` in `Hstar.Observation.Completion`. -/
def paProp (sym : ℕ) : (A : RType) → A.Carrier → Prop
  | .prod (.prod .nat .nat) .nat =>
      if sym = addSym then fun p => p.1.1 + p.1.2 = p.2
      else if sym = mulSym then fun p => p.1.1 * p.1.2 = p.2
      else fun _ => False
  | _ => fun _ => False

def paEnv : RelEnv where
  prop := paProp
  cls := fun sym A => app (embed (classifyEnum A.testable)) (pureBoxes A.testable.toTestable (paProp sym A))
  valid := fun sym A => classifies_pureBoxes A.testable (paProp sym A)

theorem paTheory_models : RelModels paEnv paTheory := by
  intro e he
  simp only [paTheory, List.mem_append] at he
  rcases he with hpeano | hrest
  · exact peanoTheory_models paEnv e hpeano
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrest
    rcases hrest with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [← (RPred.classifies paEnv _).le_iff (RPred.classifies paEnv _)]
      intro _ _; rfl
    · rw [← (RPred.classifies paEnv _).le_iff (RPred.classifies paEnv _)]
      intro _ h; exact h
    · rw [← (RPred.classifies paEnv _).le_iff (RPred.classifies paEnv _)]
      intro n h; exact Nat.succ_ne_zero n h
    · rw [← (RPred.classifies paEnv _).le_iff (RPred.classifies paEnv _)]
      intro ⟨m, n⟩ h; exact Nat.succ.inj h
    · rw [← (RPred.classifies paEnv _).le_iff (RPred.classifies paEnv _)]
      intro ⟨x, z⟩ h; exact h
    · rw [← (RPred.classifies paEnv _).le_iff (RPred.classifies paEnv _)]
      intro ⟨x, z⟩ h; exact h
    · rw [← (RPred.classifies paEnv _).le_iff (RPred.classifies paEnv _)]
      intro ⟨⟨x, k⟩, z⟩ h
      refine ⟨x + k, rfl, ?_⟩
      change (x + k) + 1 = z
      exact h
    · rw [← (RPred.classifies paEnv _).le_iff (RPred.classifies paEnv _)]
      intro ⟨⟨x, k⟩, z⟩ ⟨w, hw, hz⟩
      dsimp only [RPred.prop, addRel, paEnv, paProp, paSuccCase, addSuccRHS, RPred.relComp,
        RPred.graph, RMor.fn, RMor.compLeft, RMor.compRight, RMor.prodL, addSym,
        Function.comp_apply] at hw hz ⊢
      simp only [↓reduceIte] at hw ⊢
      exact Eq.trans (congrArg Nat.succ hw) hz
    · rw [← (RPred.classifies paEnv _).le_iff (RPred.classifies paEnv _)]
      intro ⟨x, z⟩ h
      have h' : x * 0 = z := h
      exact h'.symm
    · rw [← (RPred.classifies paEnv _).le_iff (RPred.classifies paEnv _)]
      intro ⟨x, z⟩ h
      change x * 0 = z
      have h' : z = 0 := h
      rw [Nat.mul_zero, h']
    · rw [← (RPred.classifies paEnv _).le_iff (RPred.classifies paEnv _)]
      intro ⟨⟨x, k⟩, z⟩ h
      simp only [RPred.prop, mulRel, paEnv, paProp, paSuccCase, RMor.fn, addSym, mulSym,
        show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Function.comp_apply] at h
      refine ⟨x * k, ?_, ?_⟩
      · simp only [RPred.prop, mulRel, paEnv, paProp, RMor.compLeft, RMor.fn, addSym, mulSym,
          show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Function.comp_apply]
      · simp only [RPred.prop, addRel, paEnv, paProp, RMor.fn, addSym, ↓reduceIte,
          Function.comp_apply]
        simpa [Nat.mul_succ] using h
    · rw [← (RPred.classifies paEnv _).le_iff (RPred.classifies paEnv _)]
      intro ⟨⟨x, k⟩, z⟩ ⟨w, hw, hz⟩
      change x * (k + 1) = z
      have hw' : x * k = w := hw
      have hz' : w + x = z := hz
      rw [Nat.mul_succ, hw', hz']

/-! ### Internal proofs of totality and functionality of `addRel` and `mulRel` -/

def zeroConstAt (A : RType) : RelProof paTheory (.top A) (.pull (.constNat A 0) .zero) :=
  .trans (.pullTopR (.constNat A 0))
    (.trans (.pullMono (.constNat A 0) paAxZeroConst)
      (.trans (.pullCompL (.constNat A 0) (.constNat .nat 0) .zero)
        (.pullMorEq (.constComp 0 (.constNat A 0)) .zero)))

def zeroToEq0 {A : RType} (m : RMor A .nat) :
    RelProof paTheory (.pull m .zero) (.pull (.pair m (.constNat A 0)) (.eq .nat)) :=
  have h : MorEq (.comp (.pair (.id .nat) (.constNat .nat 0)) m) (.pair m (.constNat A 0)) :=
    .trans (.pairComp _ _ m) (.pairCongr (.compIdL m) (.constComp 0 m))
  .trans (.pullMono m paAxZeroUniq) (.trans (.pullCompL m _ (.eq .nat)) (.pullMorEq h (.eq .nat)))

def eq0ToZero {A : RType} (m : RMor A .nat) :
    RelProof paTheory (.pull (.pair m (.constNat A 0)) (.eq .nat)) (.pull m .zero) :=
  .trans (.andIntro (.refl _) (.trans (.topIntro _) (zeroConstAt A)))
    (eqSubstSimple m (.constNat A 0) .zero)

/-- Internal proof of **totality of `addRel`** in `RelProof paTheory` (via `igInduct`). -/
def addRelTotal : RelProof paTheory (.top (.prod .nat .nat)) (.existsFst addRel) := by
  refine .natParamSndInduct paAxExh paAxGen ?_ ?_
  · -- Base case: `y = 0 ⊢ ∃ z, addRel((x, y), z)` (witness `z = x`)
    let xM : RMor (.prod .nat .nat) .nat := .fst .nat .nat
    let yM : RMor (.prod .nat .nat) .nat := .snd .nat .nat
    let z0 : RMor (.prod .nat .nat) .nat := .constNat (.prod .nat .nat) 0
    let mQ : RMor (.prod (.prod .nat .nat) .nat) binOpTy :=
      .pair (.pair (.comp xM (.fst _ _)) (.snd _ _)) (.comp xM (.fst _ _))
    let q : RPred (.prod (.prod .nat .nat) .nat) := .pull mQ addRel
    let hAdd0 : RelProof paTheory (.top (.prod .nat .nat)) (.pull (.pair (.id _) z0) q) :=
      .trans (eqReflOf xM)
        (.trans (.pullMono (.pair xM xM) paAxAddZeroR)
          (.trans (.pullCompL (.pair xM xM) paZeroCase addRel)
            (.trans (.pullMorEq (morEq (f := .comp paZeroCase (.pair xM xM)) (g := .comp mQ (.pair (.id _) z0)) rfl) addRel)
              (.pullCompR (.pair (.id _) z0) mQ addRel))))
    exact .trans
      (.andIntro (zeroToEq0 yM) (.trans (.topIntro _) hAdd0))
      (.trans (eqSubstOn yM z0 q)
        (.trans (.pullCompL (.pair (.id _) yM) mQ addRel)
          (.trans (.pullMorEq (morEq (f := .comp mQ (.pair (.id _) yM)) (g := .pair (.id _) xM) rfl) addRel)
            (.existsLift xM addRel))))
  · -- Step case: `∃ w, addRel((x, k), w) ⊢ ∃ z, addRel((x, k + 1), z)` (witness `z = w + 1`)
    refine .trans ?_ (.beckChevalleyExistsL (.prodR .succ) addRel)
    let wM : RMor binOpTy .nat := .snd (.prod .nat .nat) .nat
    let zM : RMor binOpTy .nat := .comp .succ wM
    let k1 : RMor binOpTy (.prod binOpTy .nat) := .pair (.pair (.fst (.prod .nat .nat) .nat) zM) wM
    let mLeftS : RMor (.prod binOpTy .nat) (.prod binOpTy .nat) :=
      .prodL (.pair (.fst (.prod .nat .nat) .nat) zM)
    let bodyS := RPred.and (.pull (.compLeft (.prod .nat .nat) .nat .nat) addRel)
      (.pull (.compRight (.prod .nat .nat) .nat .nat) (.graph .succ))
    let d1 : RelProof paTheory addRel (.pull (.pair (.id binOpTy) wM) (.pull mLeftS bodyS)) :=
      .trans
        (.andIntro
          (.trans (.pullIdR addRel)
            (.trans (.pullMorEq (morEq (f := .id binOpTy) (g := .comp (.compLeft (.prod .nat .nat) .nat .nat) k1) rfl) addRel)
              (.pullCompR k1 (.compLeft (.prod .nat .nat) .nat .nat) addRel)))
          (.trans (.topIntro _)
            (.trans (eqReflOf zM)
              (.trans (.pullMorEq (morEq (f := .pair zM zM) (g := .comp (.prodL .succ) (.comp (.compRight (.prod .nat .nat) .nat .nat) k1)) rfl) (.eq .nat))
                (.trans (.pullCompR (.comp (.compRight (.prod .nat .nat) .nat .nat) k1) (.prodL .succ) (.eq .nat))
                  (.pullCompR k1 (.compRight (.prod .nat .nat) .nat .nat) (.graph .succ)))))))
        (.trans (.pullAndL k1 _ _)
          (.trans (.pullMorEq (morEq (f := k1) (g := .comp mLeftS (.pair (.id binOpTy) wM)) rfl) bodyS)
            (.pullCompR (.pair (.id binOpTy) wM) mLeftS bodyS)))
    exact .existsIntro
      (.trans (.trans d1 (.existsLift wM _))
        (.trans (.beckChevalleyExistsL (.pair (.fst (.prod .nat .nat) .nat) zM) _)
          (.trans (.pullMono _ paAxAddSuccR)
            (.trans (.pullCompL _ paSuccCase addRel)
              (.trans
                (.pullMorEq
                  (morEq (f := .comp paSuccCase (.pair (.fst (.prod .nat .nat) .nat) zM))
                         (g := .comp (.comp (.prodL (.prodR .succ)) (.prodL (.fst (.prod .nat .nat) .nat)))
                                 (.pair (.id binOpTy) zM)) rfl) addRel)
                (.trans (.pullCompR (.pair (.id binOpTy) zM) _ addRel)
                  (.trans (.pullMono (.pair (.id binOpTy) zM)
                    (.pullCompR (.prodL (.fst (.prod .nat .nat) .nat)) (.prodL (.prodR .succ)) addRel))
                    (.trans (.existsLift zM _)
                      (.beckChevalleyExistsL (.fst (.prod .nat .nat) .nat) _)))))))))

/-- Helper: universalize `func` on `Nat × Nat` so `natParamSndInduct` can prove it by induction. -/
def funcProp (R : RPred binOpTy) : RPred (.prod .nat .nat) :=
  .forallFst (.forallFst
    (.impl
      (.and (.pull (.fst binOpTy .nat) R) (.pull (.dupArg (.prod .nat .nat) .nat) R))
      (.pull (.dupOut (.prod .nat .nat) .nat) (.eq .nat))))

def funcOfFuncProp {R : RPred binOpTy}
    (h : RelProof paTheory (.top (.prod .nat .nat)) (funcProp R)) :
    RelProof paTheory
      (.and (.pull (.fst binOpTy .nat) R) (.pull (.dupArg (.prod .nat .nat) .nat) R))
      (.pull (.dupOut (.prod .nat .nat) .nat) (.eq .nat)) :=
  let h1 : RelProof paTheory (.top binOpTy)
      (.forallFst (.impl
        (.and (.pull (.fst binOpTy .nat) R) (.pull (.dupArg (.prod .nat .nat) .nat) R))
        (.pull (.dupOut (.prod .nat .nat) .nat) (.eq .nat)))) :=
    .trans (.pullTopR (.fst (.prod .nat .nat) .nat)) (.forallElim h)
  let h2 : RelProof paTheory (.top (.prod binOpTy .nat))
      (.impl
        (.and (.pull (.fst binOpTy .nat) R) (.pull (.dupArg (.prod .nat .nat) .nat) R))
        (.pull (.dupOut (.prod .nat .nat) .nat) (.eq .nat))) :=
    .trans (.pullTopR (.fst binOpTy .nat)) (.forallElim h1)
  .trans (.andIntro (.topIntro _) (.refl _)) (.implElim h2)

/-- Internal proof of **functionality of `addRel`** in `RelProof paTheory` (via `igInduct`). -/
def addRelFunc :
    RelProof paTheory
      (.and (.pull (.fst binOpTy .nat) addRel) (.pull (.dupArg (.prod .nat .nat) .nat) addRel))
      (.pull (.dupOut (.prod .nat .nat) .nat) (.eq .nat)) := by
  refine funcOfFuncProp (.natParamSndInduct paAxExh paAxGen ?_ ?_)
  · -- Base case (`y = 0`): `addRel((x, 0), z₁) ∧ addRel((x, 0), z₂) → z₁ = z₂`
    refine .forallIntro (.forallIntro (.implIntro ?_))
    let X := RType.prod binOpTy .nat
    let xM : RMor X .nat := .comp (.fst .nat .nat) (.comp (.fst (.prod .nat .nat) .nat) (.fst binOpTy .nat))
    let yM : RMor X .nat := .comp (.snd .nat .nat) (.comp (.fst (.prod .nat .nat) .nat) (.fst binOpTy .nat))
    let z1 : RMor X .nat := .comp (.snd (.prod .nat .nat) .nat) (.fst binOpTy .nat)
    let z2 : RMor X .nat := .snd binOpTy .nat
    let z0 : RMor X .nat := .constNat X 0
    let hY0 : RelProof paTheory
        (.and (.pull (.fst binOpTy .nat) (.pull (.fst (.prod .nat .nat) .nat) (.pull (.snd .nat .nat) .zero)))
              (.and (.pull (.fst binOpTy .nat) addRel) (.pull (.dupArg (.prod .nat .nat) .nat) addRel)))
        (.pull (.pair z0 yM) (.eq .nat)) :=
      .trans (.andElimL _ _)
        (.trans (.pullCompL _ _ _)
          (.trans (.pullCompL _ _ .zero)
            (.trans (zeroToEq0 _)
              (.trans (.pullMorEq (morEq rfl) (.eq .nat)) (eqSymmOn yM z0)))))
    let mq1 : RMor (.prod X .nat) binOpTy :=
      .pair (.pair (.comp xM (.fst X .nat)) (.snd X .nat)) (.comp z1 (.fst X .nat))
    let mq2 : RMor (.prod X .nat) binOpTy :=
      .pair (.pair (.comp xM (.fst X .nat)) (.snd X .nat)) (.comp z2 (.fst X .nat))
    let q1 : RPred (.prod X .nat) := .pull mq1 addRel
    let q2 : RPred (.prod X .nat) := .pull mq2 addRel
    let dEq1 : RelProof paTheory _ (.pull (.pair z1 xM) (.eq .nat)) :=
      .trans
        (.andIntro hY0
          (.trans (.andElimR _ _)
            (.trans (.andElimL _ _)
              (.trans (.pullMorEq (morEq (f := .fst binOpTy .nat) (g := .comp mq1 (.pair (.id X) yM)) rfl) addRel)
                (.pullCompR (.pair (.id X) yM) mq1 addRel)))))
        (.trans (eqSubstOn z0 yM q1)
          (.trans (.pullCompL (.pair (.id X) z0) mq1 addRel)
            (.trans (.pullMorEq (morEq (f := .comp mq1 (.pair (.id X) z0)) (g := .comp paZeroCase (.pair xM z1)) rfl) addRel)
              (.trans (.pullCompR (.pair xM z1) paZeroCase addRel)
                (.trans (.pullMono (.pair xM z1) paAxAddZeroL) (eqSymmOn xM z1))))))
    let dEq2 : RelProof paTheory _ (.pull (.pair xM z2) (.eq .nat)) :=
      .trans
        (.andIntro hY0
          (.trans (.andElimR _ _)
            (.trans (.andElimR _ _)
              (.trans (.pullMorEq (morEq (f := .dupArg (.prod .nat .nat) .nat) (g := .comp mq2 (.pair (.id X) yM)) rfl) addRel)
                (.pullCompR (.pair (.id X) yM) mq2 addRel)))))
        (.trans (eqSubstOn z0 yM q2)
          (.trans (.pullCompL (.pair (.id X) z0) mq2 addRel)
            (.trans (.pullMorEq (morEq (f := .comp mq2 (.pair (.id X) z0)) (g := .comp paZeroCase (.pair xM z2)) rfl) addRel)
              (.trans (.pullCompR (.pair xM z2) paZeroCase addRel)
                (.pullMono (.pair xM z2) paAxAddZeroL)))))
    exact .trans (.andIntro dEq1 dEq2)
      (.trans (eqTransOn z1 xM z2) (.pullMorEq (morEq rfl) (.eq .nat)))
  · -- Step case: `funcProp addRel (x, k) ⊢ funcProp addRel (x, k + 1)`
    refine .trans ?_ (.beckChevalleyForall (.prodR .succ) _)
    refine .forallIntro (.trans ?_ (.beckChevalleyForall (.prodL (.prodR .succ)) _))
    refine .forallIntro (.trans ?_ (.pullImplL (.prodL (.prodL (.prodR .succ))) _ _))
    refine .implIntro ?_
    let X := RType.prod binOpTy .nat
    let kS : RMor X X := .prodL (.prodL (.prodR .succ))
    let qIH := funcProp addRel
    let m1Base : RMor X binOpTy := .fst binOpTy .nat
    let m2Base : RMor X binOpTy := .dupArg (.prod .nat .nat) .nat
    let dA1 : RelProof paTheory (.pull kS (.and (.pull (.fst binOpTy .nat) addRel)
        (.pull (.dupArg (.prod .nat .nat) .nat) addRel)))
        (.pull m1Base addSuccRHS) :=
      .trans (.pullMono kS (.andElimL _ _))
        (.trans (.pullCompL kS (.fst binOpTy .nat) addRel)
          (.trans (.pullMorEq (morEq (f := .comp (.fst binOpTy .nat) kS) (g := .comp paSuccCase m1Base) rfl) addRel)
            (.trans (.pullCompR m1Base paSuccCase addRel) (.pullMono m1Base paAxAddSuccL))))
    let dA2 : RelProof paTheory (.pull kS (.and (.pull (.fst binOpTy .nat) addRel)
        (.pull (.dupArg (.prod .nat .nat) .nat) addRel)))
        (.pull m2Base addSuccRHS) :=
      .trans (.pullMono kS (.andElimR _ _))
        (.trans (.pullCompL kS (.dupArg (.prod .nat .nat) .nat) addRel)
          (.trans (.pullMorEq (morEq (f := .comp (.dupArg (.prod .nat .nat) .nat) kS) (g := .comp paSuccCase m2Base) rfl) addRel)
            (.trans (.pullCompR m2Base paSuccCase addRel) (.pullMono m2Base paAxAddSuccL))))
    -- Unpack both `addSuccRHS` existentials (`w1, w2`) on `Y = (X × Nat) × Nat`
    let Y := RType.prod (.prod X .nat) .nat
    let xyY : RMor Y (.prod .nat .nat) :=
      .comp (.fst (.prod .nat .nat) .nat) (.comp (.fst binOpTy .nat) (.comp (.fst X .nat) (.fst (.prod X .nat) .nat)))
    let z1Y : RMor Y .nat := .comp (.snd (.prod .nat .nat) .nat) (.comp (.fst binOpTy .nat) (.comp (.fst X .nat) (.fst (.prod X .nat) .nat)))
    let z2Y : RMor Y .nat := .comp (.snd binOpTy .nat) (.comp (.fst X .nat) (.fst (.prod X .nat) .nat))
    let w1Y : RMor Y .nat := .comp (.snd X .nat) (.fst (.prod X .nat) .nat)
    let w2Y : RMor Y .nat := .snd (.prod X .nat) .nat
    let bodyS := RPred.and (.pull (.compLeft (.prod .nat .nat) .nat .nat) addRel)
      (.pull (.compRight (.prod .nat .nat) .nat .nat) (.graph .succ))
    let srcY : RPred Y :=
      .and (.pull (.fst (.prod X .nat) .nat) (.pull (.fst X .nat)
        (.pull (.fst binOpTy .nat) (.pull (.fst (.prod .nat .nat) .nat) qIH))))
        (.and (.pull (.fst (.prod X .nat) .nat) (.pull (.prodL m1Base) bodyS))
              (.pull (.prodL (.fst X .nat)) (.pull (.prodL m2Base) bodyS)))
    let dIH_w : RelProof paTheory srcY (.pull (.pair w1Y w2Y) (.eq .nat)) := by
      let inst1 : RMor Y binOpTy := .pair xyY w1Y
      let inst2 : RMor Y (.prod binOpTy .nat) := .pair inst1 w2Y
      let hQ : RelProof paTheory srcY (.pull inst2
          (.impl (.and (.pull (.fst binOpTy .nat) addRel) (.pull (.dupArg (.prod .nat .nat) .nat) addRel))
            (.pull (.dupOut (.prod .nat .nat) .nat) (.eq .nat)))) :=
        .trans (.andElimL _ _)
          (.trans (.pullCompL _ _ _)
            (.trans (.pullCompL _ _ _)
              (.trans (.pullCompL _ _ qIH)
                (.trans (.pullMorEq (morEq (f := .comp (.fst (.prod .nat .nat) .nat) (.comp (.fst binOpTy .nat) (.comp (.fst X .nat) (.fst (.prod X .nat) .nat)))) (g := .comp (.fst (.prod .nat .nat) .nat) inst1) rfl) qIH)
                  (.trans (.pullCompR inst1 (.fst (.prod .nat .nat) .nat) qIH)
                    (.trans (.pullMono inst1 (.forallCounit _))
                      (.trans (.pullMorEq (morEq (f := inst1) (g := .comp (.fst binOpTy .nat) inst2) rfl) _)
                        (.trans (.pullCompR inst2 (.fst binOpTy .nat) _)
                          (.pullMono inst2 (.forallCounit _))))))))))
      let hW1 : RelProof paTheory srcY (.pull inst2 (.pull (.fst binOpTy .nat) addRel)) :=
        .trans (.andElimR _ _) (.trans (.andElimL _ _)
          (.trans (.pullCompL _ _ bodyS)
            (.trans (.pullMono _ (.andElimL _ _))
              (.trans (.pullCompL _ _ addRel)
                (.trans (.pullMorEq (morEq (f := .comp (.compLeft (.prod .nat .nat) .nat .nat) (.comp (.prodL m1Base) (.fst (.prod X .nat) .nat))) (g := .comp (.fst binOpTy .nat) inst2) rfl) addRel)
                  (.pullCompR inst2 (.fst binOpTy .nat) addRel))))))
      let hW2 : RelProof paTheory srcY (.pull inst2 (.pull (.dupArg (.prod .nat .nat) .nat) addRel)) :=
        .trans (.andElimR _ _) (.trans (.andElimR _ _)
          (.trans (.pullCompL _ _ bodyS)
            (.trans (.pullMono _ (.andElimL _ _))
              (.trans (.pullCompL _ _ addRel)
                (.trans (.pullMorEq (morEq (f := .comp (.compLeft (.prod .nat .nat) .nat .nat) (.comp (.prodL m2Base) (.prodL (.fst X .nat)))) (g := .comp (.dupArg (.prod .nat .nat) .nat) inst2) rfl) addRel)
                  (.pullCompR inst2 (.dupArg (.prod .nat .nat) .nat) addRel))))))
      exact .trans
        (.andIntro hQ (.trans (.andIntro hW1 hW2) (.pullAndL inst2 _ _)))
        (.trans (.pullAndL inst2 _ _)
          (.trans (.pullMono inst2 (.mp _ _))
            (.trans (.pullCompL inst2 _ (.eq .nat))
              (.pullMorEq (morEq (f := .comp (.dupOut (.prod .nat .nat) .nat) inst2) (g := .pair w1Y w2Y) rfl) (.eq .nat)))))
    let dZ1 : RelProof paTheory srcY (.pull (.pair z1Y (.comp .succ w1Y)) (.eq .nat)) :=
      .trans (.andElimR _ _) (.trans (.andElimL _ _)
        (.trans (.pullCompL _ _ bodyS)
          (.trans (.pullMono _ (.andElimR _ _))
            (.trans (.pullCompL _ _ (.graph .succ))
              (.trans (.pullCompL _ (.prodL .succ) (.eq .nat))
                (.trans (.pullMorEq (morEq (f := .comp (.prodL .succ) (.comp (.compRight (.prod .nat .nat) .nat .nat) (.comp (.prodL m1Base) (.fst (.prod X .nat) .nat)))) (g := .pair (.comp .succ w1Y) z1Y) rfl) (.eq .nat))
                  (eqSymmOn (.comp .succ w1Y) z1Y)))))))
    let dZ2 : RelProof paTheory srcY (.pull (.pair (.comp .succ w2Y) z2Y) (.eq .nat)) :=
      .trans (.andElimR _ _) (.trans (.andElimR _ _)
        (.trans (.pullCompL _ _ bodyS)
          (.trans (.pullMono _ (.andElimR _ _))
            (.trans (.pullCompL _ _ (.graph .succ))
              (.trans (.pullCompL _ (.prodL .succ) (.eq .nat))
                (.pullMorEq (morEq (f := .comp (.prodL .succ) (.comp (.compRight (.prod .nat .nat) .nat .nat) (.comp (.prodL m2Base) (.prodL (.fst X .nat))))) (g := .pair (.comp .succ w2Y) z2Y) rfl) (.eq .nat)))))))
    let dEnd : RelProof paTheory srcY
        (.pull (.fst (.prod X .nat) .nat) (.pull (.fst X .nat) (.pull kS (.pull (.dupOut (.prod .nat .nat) .nat) (.eq .nat))))) :=
      .trans
        (.andIntro
          (.trans (.andIntro dZ1 (.trans dIH_w (eqCongrOn .succ w1Y w2Y)))
            (eqTransOn z1Y (.comp .succ w1Y) (.comp .succ w2Y)))
          dZ2)
        (.trans (eqTransOn z1Y (.comp .succ w2Y) z2Y)
          (.trans (.pullMorEq (morEq (f := .pair z1Y z2Y) (g := .comp (.dupOut (.prod .nat .nat) .nat) (.comp kS (.comp (.fst X .nat) (.fst (.prod X .nat) .nat)))) rfl) (.eq .nat))
            (.trans (.pullCompR (.comp kS (.comp (.fst X .nat) (.fst (.prod X .nat) .nat))) (.dupOut (.prod .nat .nat) .nat) (.eq .nat))
              (.trans (.pullCompR (.comp (.fst X .nat) (.fst (.prod X .nat) .nat)) kS _)
                (.pullCompR (.fst (.prod X .nat) .nat) (.fst X .nat) _)))))
    -- Pack the two existentials back up
    let hPack1 : RelProof paTheory
        (.and (.pull (.fst binOpTy .nat) (.pull (.fst (.prod .nat .nat) .nat) qIH))
              (.pull kS (.and (.pull (.fst binOpTy .nat) addRel) (.pull (.dupArg (.prod .nat .nat) .nat) addRel))))
        (.existsFst (.and (.pull (.fst X .nat) (.pull (.fst binOpTy .nat) (.pull (.fst (.prod .nat .nat) .nat) qIH)))
          (.and (.pull (.prodL m1Base) bodyS) (.pull (.fst X .nat) (.pull m2Base addSuccRHS))))) :=
      .trans
        (.andIntro (.andElimL _ _)
          (.trans (.andIntro (.trans (.andElimR _ _) dA1) (.trans (.andElimR _ _) dA2))
            (.trans (.andMono (.beckChevalleyExists m1Base bodyS) (.refl _)) (existsAndL _ _).mp)))
        (existsAndR _ _).mp
    exact .trans hPack1
      (.existsIntro
        (.trans
          (.andIntro (.andElimL _ _)
            (.trans (.andElimR _ _)
              (.trans (.andMono (.refl _) (.trans (.pullCompL _ _ _)
                (.trans (.beckChevalleyExists _ bodyS)
                  (.existsMono (.trans (.pullMorEq (morEq (f := .prodL (.comp m2Base (.fst X .nat))) (g := .comp (.prodL m2Base) (.prodL (.fst X .nat))) rfl) bodyS)
                    (.pullCompR (.prodL (.fst X .nat)) (.prodL m2Base) bodyS))))))
                (existsAndR _ _).mp)))
          (.trans (existsAndR _ _).mp (.existsIntro dEnd))))

/-- **Internal `IsFunRel` theorem for `addRel`:** totality and functionality proved inside `RelProof paTheory`! -/
def addRelIsFun : IsFunRel paTheory addRel := ⟨addRelTotal, addRelFunc⟩

/-- Internal proof of **totality of `mulRel`** in `RelProof paTheory` (via `igInduct` + `addRelTotal`). -/
def mulRelTotal : RelProof paTheory (.top (.prod .nat .nat)) (.existsFst mulRel) := by
  refine .natParamSndInduct paAxExh paAxGen ?_ ?_
  · -- Base case: `y = 0 ⊢ ∃ z, mulRel((x, y), z)` (witness `z = 0`)
    let xM : RMor (.prod .nat .nat) .nat := .fst .nat .nat
    let yM : RMor (.prod .nat .nat) .nat := .snd .nat .nat
    let z0 : RMor (.prod .nat .nat) .nat := .constNat (.prod .nat .nat) 0
    let mQ : RMor (.prod (.prod .nat .nat) .nat) binOpTy :=
      .pair (.pair (.comp xM (.fst _ _)) (.snd _ _)) (.comp z0 (.fst _ _))
    let q : RPred (.prod (.prod .nat .nat) .nat) := .pull mQ mulRel
    let hMul0 : RelProof paTheory (.top (.prod .nat .nat)) (.pull (.pair (.id _) z0) q) :=
      .trans (zeroConstAt (.prod .nat .nat))
        (.trans (.pullMorEq (morEq (f := .constNat (.prod .nat .nat) 0) (g := .comp (.snd .nat .nat) (.pair xM z0)) rfl) .zero)
          (.trans (.pullCompR (.pair xM z0) (.snd .nat .nat) .zero)
            (.trans (.pullMono (.pair xM z0) paAxMulZeroR)
              (.trans (.pullCompL (.pair xM z0) paZeroCase mulRel)
                (.trans (.pullMorEq (morEq (f := .comp paZeroCase (.pair xM z0)) (g := .comp mQ (.pair (.id _) z0)) rfl) mulRel)
                  (.pullCompR (.pair (.id _) z0) mQ mulRel))))))
    exact .trans
      (.andIntro (zeroToEq0 yM) (.trans (.topIntro _) hMul0))
      (.trans (eqSubstOn yM z0 q)
        (.trans (.pullCompL (.pair (.id _) yM) mQ mulRel)
          (.trans (.pullMorEq (morEq (f := .comp mQ (.pair (.id _) yM)) (g := .pair (.id _) z0) rfl) mulRel)
            (.existsLift z0 mulRel))))
  · -- Step case: `∃ w, mulRel((x, k), w) ⊢ ∃ z, mulRel((x, k + 1), z)` via `addRelTotal`!
    refine .trans ?_ (.beckChevalleyExistsL (.prodR .succ) mulRel)
    let xM : RMor binOpTy .nat := .comp (.fst .nat .nat) (.fst (.prod .nat .nat) .nat)
    let wM : RMor binOpTy .nat := .snd (.prod .nat .nat) .nat
    let wxM : RMor binOpTy (.prod .nat .nat) := .pair wM xM
    let hAdd : RelProof paTheory (.top binOpTy) (.existsFst (.pull (.prodL wxM) addRel)) :=
      .trans (.pullTopR wxM) (.trans (.pullMono wxM addRelTotal) (.beckChevalleyExists wxM addRel))
    let step1 : RelProof paTheory mulRel
        (.existsFst (.and (.pull (.fst binOpTy .nat) mulRel) (.pull (.prodL wxM) addRel))) :=
      .trans (.andIntro (.refl mulRel) (.trans (.topIntro mulRel) hAdd)) (existsAndR mulRel _).mp
    -- Context `Z = binOpTy × Nat` with `(((x, k), w), z)`
    let Z := RType.prod binOpTy .nat
    let mOut : RMor Z binOpTy := .pair (.comp (.fst (.prod .nat .nat) .nat) (.fst binOpTy .nat)) (.snd binOpTy .nat)
    let wZ : RMor Z .nat := .comp (.snd (.prod .nat .nat) .nat) (.fst binOpTy .nat)
    let kWitness : RMor Z (.prod binOpTy .nat) := .pair mOut wZ
    let mAddSub : RMor (.prod binOpTy .nat) binOpTy :=
      .pair (.pair (.snd binOpTy .nat)
          (.comp (.fst .nat .nat) (.comp (.fst (.prod .nat .nat) .nat) (.fst binOpTy .nat))))
        (.comp (.snd (.prod .nat .nat) .nat) (.fst binOpTy .nat))
    let mulBody := RPred.and (.pull (.compLeft (.prod .nat .nat) .nat .nat) mulRel)
      (.pull mAddSub addRel)
    let dWitness : RelProof paTheory
        (.and (.pull (.fst binOpTy .nat) mulRel) (.pull (.prodL wxM) addRel))
        (.pull (.pair (.id Z) wZ) (.pull (.prodL mOut) mulBody)) :=
      .trans
        (.andIntro
          (.trans (.andElimL _ _)
            (.trans (.pullMorEq (morEq (f := .fst binOpTy .nat) (g := .comp (.compLeft (.prod .nat .nat) .nat .nat) kWitness) rfl) mulRel)
              (.pullCompR kWitness (.compLeft (.prod .nat .nat) .nat .nat) mulRel)))
          (.trans (.andElimR _ _)
            (.trans (.pullMorEq (morEq (f := .prodL wxM) (g := .comp mAddSub kWitness) rfl) addRel)
              (.pullCompR kWitness mAddSub addRel))))
        (.trans (.pullAndL kWitness _ _)
          (.trans (.pullMorEq (morEq (f := kWitness) (g := .comp (.prodL mOut) (.pair (.id Z) wZ)) rfl) mulBody)
            (.pullCompR (.pair (.id Z) wZ) (.prodL mOut) mulBody)))
    exact .existsIntro
      (.trans step1
        (.trans
          (.existsMono
            (.trans (.trans dWitness (.existsLift wZ _))
              (.trans (.beckChevalleyExistsL mOut mulBody)
                (.trans (.pullMono mOut paAxMulSuccR)
                  (.trans (.pullCompL mOut paSuccCase mulRel)
                    (.trans
                      (.pullMorEq
                        (morEq (f := .comp paSuccCase mOut)
                               (g := .comp (.prodL (.prodR .succ)) (.prodL (.fst (.prod .nat .nat) .nat))) rfl)
                        mulRel)
                      (.pullCompR (.prodL (.fst (.prod .nat .nat) .nat)) (.prodL (.prodR .succ)) mulRel)))))))
          (.beckChevalleyExistsL (.fst (.prod .nat .nat) .nat) _)))

/-- Internal proof of **functionality of `mulRel`** in `RelProof paTheory` (via `igInduct` + `addRelFunc`). -/
def mulRelFunc :
    RelProof paTheory
      (.and (.pull (.fst binOpTy .nat) mulRel) (.pull (.dupArg (.prod .nat .nat) .nat) mulRel))
      (.pull (.dupOut (.prod .nat .nat) .nat) (.eq .nat)) := by
  refine funcOfFuncProp (.natParamSndInduct paAxExh paAxGen ?_ ?_)
  · -- Base case (`y = 0`): `mulRel((x, 0), z₁) ∧ mulRel((x, 0), z₂) → z₁ = 0 ∧ z₂ = 0 → z₁ = z₂`
    refine .forallIntro (.forallIntro (.implIntro ?_))
    let X := RType.prod binOpTy .nat
    let xM : RMor X .nat := .comp (.fst .nat .nat) (.comp (.fst (.prod .nat .nat) .nat) (.fst binOpTy .nat))
    let yM : RMor X .nat := .comp (.snd .nat .nat) (.comp (.fst (.prod .nat .nat) .nat) (.fst binOpTy .nat))
    let z1 : RMor X .nat := .comp (.snd (.prod .nat .nat) .nat) (.fst binOpTy .nat)
    let z2 : RMor X .nat := .snd binOpTy .nat
    let z0 : RMor X .nat := .constNat X 0
    let hY0 : RelProof paTheory
        (.and (.pull (.fst binOpTy .nat) (.pull (.fst (.prod .nat .nat) .nat) (.pull (.snd .nat .nat) .zero)))
              (.and (.pull (.fst binOpTy .nat) mulRel) (.pull (.dupArg (.prod .nat .nat) .nat) mulRel)))
        (.pull (.pair z0 yM) (.eq .nat)) :=
      .trans (.andElimL _ _)
        (.trans (.pullCompL _ _ _)
          (.trans (.pullCompL _ _ .zero)
            (.trans (zeroToEq0 _)
              (.trans (.pullMorEq (morEq rfl) (.eq .nat)) (eqSymmOn yM z0)))))
    let mq1 : RMor (.prod X .nat) binOpTy :=
      .pair (.pair (.comp xM (.fst X .nat)) (.snd X .nat)) (.comp z1 (.fst X .nat))
    let mq2 : RMor (.prod X .nat) binOpTy :=
      .pair (.pair (.comp xM (.fst X .nat)) (.snd X .nat)) (.comp z2 (.fst X .nat))
    let q1 : RPred (.prod X .nat) := .pull mq1 mulRel
    let q2 : RPred (.prod X .nat) := .pull mq2 mulRel
    let dEq1 : RelProof paTheory _ (.pull (.pair z1 z0) (.eq .nat)) :=
      .trans
        (.andIntro hY0
          (.trans (.andElimR _ _)
            (.trans (.andElimL _ _)
              (.trans (.pullMorEq (morEq (f := .fst binOpTy .nat) (g := .comp mq1 (.pair (.id X) yM)) rfl) mulRel)
                (.pullCompR (.pair (.id X) yM) mq1 mulRel)))))
        (.trans (eqSubstOn z0 yM q1)
          (.trans (.pullCompL (.pair (.id X) z0) mq1 mulRel)
            (.trans (.pullMorEq (morEq (f := .comp mq1 (.pair (.id X) z0)) (g := .comp paZeroCase (.pair xM z1)) rfl) mulRel)
              (.trans (.pullCompR (.pair xM z1) paZeroCase mulRel)
                (.trans (.pullMono (.pair xM z1) paAxMulZeroL)
                  (.trans (.pullCompL (.pair xM z1) (.snd .nat .nat) .zero)
                    (.trans (.pullMorEq (morEq (f := .comp (.snd .nat .nat) (.pair xM z1)) (g := z1) rfl) .zero) (zeroToEq0 z1))))))))
    let dEq2 : RelProof paTheory _ (.pull (.pair z0 z2) (.eq .nat)) :=
      .trans
        (.andIntro hY0
          (.trans (.andElimR _ _)
            (.trans (.andElimR _ _)
              (.trans (.pullMorEq (morEq (f := .dupArg (.prod .nat .nat) .nat) (g := .comp mq2 (.pair (.id X) yM)) rfl) mulRel)
                (.pullCompR (.pair (.id X) yM) mq2 mulRel)))))
        (.trans (eqSubstOn z0 yM q2)
          (.trans (.pullCompL (.pair (.id X) z0) mq2 mulRel)
            (.trans (.pullMorEq (morEq (f := .comp mq2 (.pair (.id X) z0)) (g := .comp paZeroCase (.pair xM z2)) rfl) mulRel)
              (.trans (.pullCompR (.pair xM z2) paZeroCase mulRel)
                (.trans (.pullMono (.pair xM z2) paAxMulZeroL)
                  (.trans (.pullCompL (.pair xM z2) (.snd .nat .nat) .zero)
                    (.trans (.pullMorEq (morEq (f := .comp (.snd .nat .nat) (.pair xM z2)) (g := z2) rfl) .zero)
                      (.trans (zeroToEq0 z2) (eqSymmOn z2 z0)))))))))
    exact .trans (.andIntro dEq1 dEq2)
      (.trans (eqTransOn z1 z0 z2) (.pullMorEq (morEq rfl) (.eq .nat)))
  · -- Step case: `funcProp mulRel (x, k) ⊢ funcProp mulRel (x, k + 1)`
    refine .trans ?_ (.beckChevalleyForall (.prodR .succ) _)
    refine .forallIntro (.trans ?_ (.beckChevalleyForall (.prodL (.prodR .succ)) _))
    refine .forallIntro (.trans ?_ (.pullImplL (.prodL (.prodL (.prodR .succ))) _ _))
    refine .implIntro ?_
    let X := RType.prod binOpTy .nat
    let kS : RMor X X := .prodL (.prodL (.prodR .succ))
    let qIH := funcProp mulRel
    let m1Base : RMor X binOpTy := .fst binOpTy .nat
    let m2Base : RMor X binOpTy := .dupArg (.prod .nat .nat) .nat
    let mulBody := RPred.and (.pull (.compLeft (.prod .nat .nat) .nat .nat) mulRel)
      (.pull (.pair (.pair (.snd binOpTy .nat)
          (.comp (.fst .nat .nat) (.comp (.fst (.prod .nat .nat) .nat) (.fst binOpTy .nat))))
        (.comp (.snd (.prod .nat .nat) .nat) (.fst binOpTy .nat))) addRel)
    let dA1 : RelProof paTheory (.pull kS (.and (.pull (.fst binOpTy .nat) mulRel)
        (.pull (.dupArg (.prod .nat .nat) .nat) mulRel)))
        (.pull m1Base mulSuccRHS) :=
      .trans (.pullMono kS (.andElimL _ _))
        (.trans (.pullCompL kS (.fst binOpTy .nat) mulRel)
          (.trans (.pullMorEq (morEq (f := .comp (.fst binOpTy .nat) kS) (g := .comp paSuccCase m1Base) rfl) mulRel)
            (.trans (.pullCompR m1Base paSuccCase mulRel) (.pullMono m1Base paAxMulSuccL))))
    let dA2 : RelProof paTheory (.pull kS (.and (.pull (.fst binOpTy .nat) mulRel)
        (.pull (.dupArg (.prod .nat .nat) .nat) mulRel)))
        (.pull m2Base mulSuccRHS) :=
      .trans (.pullMono kS (.andElimR _ _))
        (.trans (.pullCompL kS (.dupArg (.prod .nat .nat) .nat) mulRel)
          (.trans (.pullMorEq (morEq (f := .comp (.dupArg (.prod .nat .nat) .nat) kS) (g := .comp paSuccCase m2Base) rfl) mulRel)
            (.trans (.pullCompR m2Base paSuccCase mulRel) (.pullMono m2Base paAxMulSuccL))))
    let Y := RType.prod (.prod X .nat) .nat
    let xyY : RMor Y (.prod .nat .nat) :=
      .comp (.fst (.prod .nat .nat) .nat) (.comp (.fst binOpTy .nat) (.comp (.fst X .nat) (.fst (.prod X .nat) .nat)))
    let xY : RMor Y .nat := .comp (.fst .nat .nat) xyY
    let z1Y : RMor Y .nat := .comp (.snd (.prod .nat .nat) .nat) (.comp (.fst binOpTy .nat) (.comp (.fst X .nat) (.fst (.prod X .nat) .nat)))
    let z2Y : RMor Y .nat := .comp (.snd binOpTy .nat) (.comp (.fst X .nat) (.fst (.prod X .nat) .nat))
    let w1Y : RMor Y .nat := .comp (.snd X .nat) (.fst (.prod X .nat) .nat)
    let w2Y : RMor Y .nat := .snd (.prod X .nat) .nat
    let srcY : RPred Y :=
      .and (.pull (.fst (.prod X .nat) .nat) (.pull (.fst X .nat)
        (.pull (.fst binOpTy .nat) (.pull (.fst (.prod .nat .nat) .nat) qIH))))
        (.and (.pull (.fst (.prod X .nat) .nat) (.pull (.prodL m1Base) mulBody))
              (.pull (.prodL (.fst X .nat)) (.pull (.prodL m2Base) mulBody)))
    let dIH_w : RelProof paTheory srcY (.pull (.pair w1Y w2Y) (.eq .nat)) := by
      let inst1 : RMor Y binOpTy := .pair xyY w1Y
      let inst2 : RMor Y (.prod binOpTy .nat) := .pair inst1 w2Y
      let hQ : RelProof paTheory srcY (.pull inst2
          (.impl (.and (.pull (.fst binOpTy .nat) mulRel) (.pull (.dupArg (.prod .nat .nat) .nat) mulRel))
            (.pull (.dupOut (.prod .nat .nat) .nat) (.eq .nat)))) :=
        .trans (.andElimL _ _)
          (.trans (.pullCompL _ _ _)
            (.trans (.pullCompL _ _ _)
              (.trans (.pullCompL _ _ qIH)
                (.trans (.pullMorEq (morEq (f := .comp (.fst (.prod .nat .nat) .nat) (.comp (.fst binOpTy .nat) (.comp (.fst X .nat) (.fst (.prod X .nat) .nat)))) (g := .comp (.fst (.prod .nat .nat) .nat) inst1) rfl) qIH)
                  (.trans (.pullCompR inst1 (.fst (.prod .nat .nat) .nat) qIH)
                    (.trans (.pullMono inst1 (.forallCounit _))
                      (.trans (.pullMorEq (morEq (f := inst1) (g := .comp (.fst binOpTy .nat) inst2) rfl) _)
                        (.trans (.pullCompR inst2 (.fst binOpTy .nat) _)
                          (.pullMono inst2 (.forallCounit _))))))))))
      let hW1 : RelProof paTheory srcY (.pull inst2 (.pull (.fst binOpTy .nat) mulRel)) :=
        .trans (.andElimR _ _) (.trans (.andElimL _ _)
          (.trans (.pullCompL _ _ mulBody)
            (.trans (.pullMono _ (.andElimL _ _))
              (.trans (.pullCompL _ _ mulRel)
                (.trans (.pullMorEq (morEq (f := .comp (.compLeft (.prod .nat .nat) .nat .nat) (.comp (.prodL m1Base) (.fst (.prod X .nat) .nat))) (g := .comp (.fst binOpTy .nat) inst2) rfl) mulRel)
                  (.pullCompR inst2 (.fst binOpTy .nat) mulRel))))))
      let hW2 : RelProof paTheory srcY (.pull inst2 (.pull (.dupArg (.prod .nat .nat) .nat) mulRel)) :=
        .trans (.andElimR _ _) (.trans (.andElimR _ _)
          (.trans (.pullCompL _ _ mulBody)
            (.trans (.pullMono _ (.andElimL _ _))
              (.trans (.pullCompL _ _ mulRel)
                (.trans (.pullMorEq (morEq (f := .comp (.compLeft (.prod .nat .nat) .nat .nat) (.comp (.prodL m2Base) (.prodL (.fst X .nat)))) (g := .comp (.dupArg (.prod .nat .nat) .nat) inst2) rfl) mulRel)
                  (.pullCompR inst2 (.dupArg (.prod .nat .nat) .nat) mulRel))))))
      exact .trans
        (.andIntro hQ (.trans (.andIntro hW1 hW2) (.pullAndL inst2 _ _)))
        (.trans (.pullAndL inst2 _ _)
          (.trans (.pullMono inst2 (.mp _ _))
            (.trans (.pullCompL inst2 _ (.eq .nat))
              (.pullMorEq (morEq (f := .comp (.dupOut (.prod .nat .nat) .nat) inst2) (g := .pair w1Y w2Y) rfl) (.eq .nat)))))
    let mAddSub : RMor (.prod binOpTy .nat) binOpTy :=
      .pair (.pair (.snd binOpTy .nat)
          (.comp (.fst .nat .nat) (.comp (.fst (.prod .nat .nat) .nat) (.fst binOpTy .nat))))
        (.comp (.snd (.prod .nat .nat) .nat) (.fst binOpTy .nat))
    let dAdd1 : RelProof paTheory srcY (.pull (.pair (.pair w1Y xY) z1Y) addRel) :=
      .trans (.andElimR _ _) (.trans (.andElimL _ _)
        (.trans (.pullCompL _ _ mulBody)
          (.trans (.pullMono _ (.andElimR _ _))
            (.trans (.pullCompL _ _ addRel)
              (.pullMorEq (morEq (f := .comp mAddSub (.comp (.prodL m1Base) (.fst (.prod X .nat) .nat))) (g := .pair (.pair w1Y xY) z1Y) rfl) addRel)))))
    let dAdd2 : RelProof paTheory srcY (.pull (.pair (.pair w2Y xY) z2Y) addRel) :=
      .trans (.andElimR _ _) (.trans (.andElimR _ _)
        (.trans (.pullCompL _ _ mulBody)
          (.trans (.pullMono _ (.andElimR _ _))
            (.trans (.pullCompL _ _ addRel)
              (.pullMorEq (morEq (f := .comp mAddSub (.comp (.prodL m2Base) (.prodL (.fst X .nat)))) (g := .pair (.pair w2Y xY) z2Y) rfl) addRel)))))
    let mqAdd : RMor (.prod Y .nat) binOpTy :=
      .pair (.pair (.snd Y .nat) (.comp xY (.fst Y .nat))) (.comp z2Y (.fst Y .nat))
    let qAdd : RPred (.prod Y .nat) := .pull mqAdd addRel
    let dAdd2' : RelProof paTheory srcY (.pull (.pair (.pair w1Y xY) z2Y) addRel) :=
      .trans
        (.andIntro dIH_w
          (.trans dAdd2
            (.trans (.pullMorEq (morEq (f := .pair (.pair w2Y xY) z2Y) (g := .comp mqAdd (.pair (.id Y) w2Y)) rfl) addRel)
              (.pullCompR (.pair (.id Y) w2Y) mqAdd addRel))))
        (.trans (eqSubstOn w1Y w2Y qAdd)
          (.trans (.pullCompL (.pair (.id Y) w1Y) mqAdd addRel)
            (.pullMorEq (morEq (f := .comp mqAdd (.pair (.id Y) w1Y)) (g := .pair (.pair w1Y xY) z2Y) rfl) addRel)))
    let dEnd : RelProof paTheory srcY
        (.pull (.fst (.prod X .nat) .nat) (.pull (.fst X .nat) (.pull kS (.pull (.dupOut (.prod .nat .nat) .nat) (.eq .nat))))) :=
      .trans (.andIntro dAdd1 dAdd2')
        (.trans (addRelIsFun.funcAt (.pair w1Y xY) z1Y z2Y)
          (.trans (.pullMorEq (morEq (f := .pair z1Y z2Y) (g := .comp (.dupOut (.prod .nat .nat) .nat) (.comp kS (.comp (.fst X .nat) (.fst (.prod X .nat) .nat)))) rfl) (.eq .nat))
            (.trans (.pullCompR (.comp kS (.comp (.fst X .nat) (.fst (.prod X .nat) .nat))) (.dupOut (.prod .nat .nat) .nat) (.eq .nat))
              (.trans (.pullCompR (.comp (.fst X .nat) (.fst (.prod X .nat) .nat)) kS _)
                (.pullCompR (.fst (.prod X .nat) .nat) (.fst X .nat) _)))))
    let hPack1 : RelProof paTheory
        (.and (.pull (.fst binOpTy .nat) (.pull (.fst (.prod .nat .nat) .nat) qIH))
              (.pull kS (.and (.pull (.fst binOpTy .nat) mulRel) (.pull (.dupArg (.prod .nat .nat) .nat) mulRel))))
        (.existsFst (.and (.pull (.fst X .nat) (.pull (.fst binOpTy .nat) (.pull (.fst (.prod .nat .nat) .nat) qIH)))
          (.and (.pull (.prodL m1Base) mulBody) (.pull (.fst X .nat) (.pull m2Base mulSuccRHS))))) :=
      .trans
        (.andIntro (.andElimL _ _)
          (.trans (.andIntro (.trans (.andElimR _ _) dA1) (.trans (.andElimR _ _) dA2))
            (.trans (.andMono (.beckChevalleyExists m1Base mulBody) (.refl _)) (existsAndL _ _).mp)))
        (existsAndR _ _).mp
    exact .trans hPack1
      (.existsIntro
        (.trans
          (.andIntro (.andElimL _ _)
            (.trans (.andElimR _ _)
              (.trans (.andMono (.refl _) (.trans (.pullCompL _ _ _)
                (.trans (.beckChevalleyExists _ mulBody)
                  (.existsMono (.trans (.pullMorEq (morEq (f := .prodL (.comp m2Base (.fst X .nat))) (g := .comp (.prodL m2Base) (.prodL (.fst X .nat))) rfl) mulBody)
                    (.pullCompR (.prodL (.fst X .nat)) (.prodL m2Base) mulBody))))))
                (existsAndR _ _).mp)))
          (.trans (existsAndR _ _).mp (.existsIntro dEnd))))

/-- **Internal `IsFunRel` theorem for `mulRel`:** totality and functionality proved inside `RelProof paTheory`! -/
def mulRelIsFun : IsFunRel paTheory mulRel := ⟨mulRelTotal, mulRelFunc⟩

/-! ## Section 5: Standard classical first-order Peano Arithmetic (`PATerm`, `PAForm`, `PADeriv`) -/

/-- First-order arithmetic terms in `n` free variables (de Bruijn indices). -/
inductive PATerm (n : ℕ) where
  | var (i : Fin n) : PATerm n
  | zero : PATerm n
  | succ (t : PATerm n) : PATerm n
  | add (t₁ t₂ : PATerm n) : PATerm n
  | mul (t₁ t₂ : PATerm n) : PATerm n

/-- Standard first-order arithmetic formulas in `n` free variables. -/
inductive PAForm : ℕ → Type where
  | eq {n : ℕ} (t₁ t₂ : PATerm n) : PAForm n
  | bot {n : ℕ} : PAForm n
  | impl {n : ℕ} (φ ψ : PAForm n) : PAForm n
  | all {n : ℕ} (φ : PAForm (n + 1)) : PAForm n

/-- Parallel substitution on terms. -/
def substTerm {m n : ℕ} (σ : Fin m → PATerm n) : PATerm m → PATerm n
  | .var i => σ i
  | .zero => .zero
  | .succ t => .succ (substTerm σ t)
  | .add t₁ t₂ => .add (substTerm σ t₁) (substTerm σ t₂)
  | .mul t₁ t₂ => .mul (substTerm σ t₁) (substTerm σ t₂)

def wkTerm {n : ℕ} : PATerm n → PATerm (n + 1) :=
  substTerm (fun i => .var i.succ)

def liftSubst {m n : ℕ} (σ : Fin m → PATerm n) : Fin (m + 1) → PATerm (n + 1) :=
  Fin.cases (.var 0) (fun i => wkTerm (σ i))

/-- Parallel substitution on formulas. -/
def substForm {m n : ℕ} (σ : Fin m → PATerm n) : PAForm m → PAForm n
  | .eq t₁ t₂ => .eq (substTerm σ t₁) (substTerm σ t₂)
  | .bot => .bot
  | .impl φ ψ => .impl (substForm σ φ) (substForm σ ψ)
  | .all φ => .all (substForm (liftSubst σ) φ)

def wkSubst (n : ℕ) : Fin n → PATerm (n + 1) := fun i => .var i.succ
def wkForm {n : ℕ} (φ : PAForm n) : PAForm (n + 1) := substForm (wkSubst n) φ

def subst0 {n : ℕ} (t : PATerm n) : Fin (n + 1) → PATerm n :=
  Fin.cases t (fun i => .var i)

def substForm0 {n : ℕ} (t : PATerm n) (φ : PAForm (n + 1)) : PAForm n :=
  substForm (subst0 t) φ

def succVar0 (n : ℕ) : Fin (n + 1) → PATerm (n + 1) :=
  Fin.cases (.succ (.var 0)) (fun i => .var i.succ)

/-- Standard `ℕ` evaluation of terms and formulas. -/
def evalTerm {n : ℕ} (v : Fin n → ℕ) : PATerm n → ℕ
  | .var i => v i
  | .zero => 0
  | .succ t => evalTerm v t + 1
  | .add t₁ t₂ => evalTerm v t₁ + evalTerm v t₂
  | .mul t₁ t₂ => evalTerm v t₁ * evalTerm v t₂

def evalForm : {n : ℕ} → (Fin n → ℕ) → PAForm n → Prop
  | _, v, .eq t₁ t₂ => evalTerm v t₁ = evalTerm v t₂
  | _, _, .bot => False
  | _, v, .impl φ ψ => evalForm v φ → evalForm v ψ
  | _, v, .all φ => ∀ k : ℕ, evalForm (Fin.cases k v) φ

/-- Standard Hilbert-style deductive system for classical first-order Peano Arithmetic (`PA`),
including arbitrary-parameter induction (`paInduct`). -/
inductive PADeriv : {n : ℕ} → PAForm n → Type where
  | axK {n : ℕ} (φ ψ : PAForm n) : PADeriv (.impl φ (.impl ψ φ))
  | axS {n : ℕ} (φ ψ χ : PAForm n) :
      PADeriv (.impl (.impl φ (.impl ψ χ)) (.impl (.impl φ ψ) (.impl φ χ)))
  | axDNE {n : ℕ} (φ : PAForm n) : PADeriv (.impl (.impl (.impl φ .bot) .bot) φ)
  | mp {n : ℕ} {φ ψ : PAForm n} : PADeriv (.impl φ ψ) → PADeriv φ → PADeriv ψ
  | allElim {n : ℕ} (φ : PAForm (n + 1)) (t : PATerm n) :
      PADeriv (.impl (.all φ) (substForm0 t φ))
  | allDist {n : ℕ} (φ ψ : PAForm (n + 1)) :
      PADeriv (.impl (.all (.impl φ ψ)) (.impl (.all φ) (.all ψ)))
  | allWk {n : ℕ} (φ : PAForm n) : PADeriv (.impl φ (.all (wkForm φ)))
  | gen {n : ℕ} {φ : PAForm (n + 1)} : PADeriv φ → PADeriv (.all φ)
  | eqRefl {n : ℕ} (t : PATerm n) : PADeriv (.eq t t)
  | eqSubst {n : ℕ} (t₁ t₂ : PATerm n) (φ : PAForm (n + 1)) :
      PADeriv (.impl (.eq t₁ t₂) (.impl (substForm0 t₂ φ) (substForm0 t₁ φ)))
  | paSuccNeZero {n : ℕ} (t : PATerm n) : PADeriv (.impl (.eq (.succ t) .zero) .bot)
  | paSuccInj {n : ℕ} (t₁ t₂ : PATerm n) :
      PADeriv (.impl (.eq (.succ t₁) (.succ t₂)) (.eq t₁ t₂))
  | paAddZero {n : ℕ} (t : PATerm n) : PADeriv (.eq (.add t .zero) t)
  | paAddSucc {n : ℕ} (t₁ t₂ : PATerm n) :
      PADeriv (.eq (.add t₁ (.succ t₂)) (.succ (.add t₁ t₂)))
  | paMulZero {n : ℕ} (t : PATerm n) : PADeriv (.eq (.mul t .zero) .zero)
  | paMulSucc {n : ℕ} (t₁ t₂ : PATerm n) :
      PADeriv (.eq (.mul t₁ (.succ t₂)) (.add (.mul t₁ t₂) t₁))
  | paInduct {n : ℕ} (φ : PAForm (n + 1)) :
      PADeriv (.impl (substForm0 .zero φ)
        (.impl (.all (.impl φ (substForm (succVar0 n) φ))) (.all φ)))

/-! ## Section 6: Translation into `RPred` / `RelProof paTheory` and main theorems -/

/-- Context type for `n` natural number variables (`0 ↦ Nat`, `n + 1 ↦ natVec n × Nat`). -/
def natVec : ℕ → RType
  | 0 => .nat
  | n + 1 => .prod (natVec n) .nat

/-- Variable projection morphism `projVar n i : natVec n → Nat`. -/
def projVar : (n : ℕ) → Fin n → RMor (natVec n) .nat
  | 0, i => i.elim0
  | n + 1, i => Fin.cases (.snd (natVec n) .nat) (fun j => .comp (projVar n j) (.fst (natVec n) .nat)) i

/-- Convert a semantic vector `(natVec n).Carrier` into an assignment `Fin n → ℕ`. -/
def vecToFin : (n : ℕ) → (natVec n).Carrier → Fin n → ℕ
  | 0, _, i => i.elim0
  | n + 1, (v, k), i => Fin.cases k (vecToFin n v) i

/-- Convert an assignment `Fin n → ℕ` into a semantic vector `(natVec n).Carrier`. -/
def finToVec : (n : ℕ) → (Fin n → ℕ) → (natVec n).Carrier
  | 0, _ => (0 : ℕ)
  | n + 1, v => (finToVec n (fun i => v i.succ), v 0)

theorem vecToFin_finToVec : (n : ℕ) → (v : Fin n → ℕ) → vecToFin n (finToVec n v) = v
  | 0, _ => funext fun i => i.elim0
  | n + 1, _ => funext fun i => Fin.cases rfl (fun j => congrFun (vecToFin_finToVec n _) j) i

theorem projVar_fn : (n : ℕ) → (i : Fin n) → (v : (natVec n).Carrier) →
    (projVar n i).fn v = vecToFin n v i
  | 0, i, _ => i.elim0
  | n + 1, i, (v, _) => by
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j; exact projVar_fn n j v

/-- Relational translation of arithmetic terms `PATerm n → Rel(natVec n, Nat)`. -/
def translateTerm {n : ℕ} : PATerm n → RPred (.prod (natVec n) .nat)
  | .var i => .graph (projVar n i)
  | .zero => .graph (.constNat (natVec n) 0)
  | .succ t => .relComp (translateTerm t) (.graph .succ)
  | .add t₁ t₂ => .relComp (pairRel (translateTerm t₁) (translateTerm t₂)) addRel
  | .mul t₁ t₂ => .relComp (pairRel (translateTerm t₁) (translateTerm t₂)) mulRel

/-- Relational translation of parallel substitutions `(Fin m → PATerm n) → Rel(natVec n, natVec m)`. -/
def translateSubst : {m n : ℕ} → (Fin m → PATerm n) → RPred (.prod (natVec n) (natVec m))
  | 0, n, _ => .graph (.constNat (natVec n) 0)
  | _ + 1, _, σ => pairRel (translateSubst (fun i => σ i.succ)) (translateTerm (σ 0))

/-- Translation of first-order arithmetic formulas `PAForm n → RPred (natVec n)`. -/
def translateForm : {n : ℕ} → PAForm n → RPred (natVec n)
  | _, .eq t₁ t₂ => relImg (pairRel (translateTerm t₁) (translateTerm t₂)) (.eq .nat)
  | n, .bot => .bot (natVec n)
  | _, .impl φ ψ => .impl (translateForm φ) (translateForm ψ)
  | _, .all φ => .forallFst (translateForm φ)

/-- Every translated arithmetic term is internally total and functional in `RelProof paTheory`. -/
def translateTermIsFun {n : ℕ} : (t : PATerm n) → IsFunRel paTheory (translateTerm t)
  | .var i => .graph (projVar n i)
  | .zero => .graph (.constNat (natVec n) 0)
  | .succ t => (translateTermIsFun t).comp (.graph .succ)
  | .add t₁ t₂ => ((translateTermIsFun t₁).pair (translateTermIsFun t₂)).comp addRelIsFun
  | .mul t₁ t₂ => ((translateTermIsFun t₁).pair (translateTermIsFun t₂)).comp mulRelIsFun

/-- Every translated parallel substitution is internally total and functional in `RelProof paTheory`. -/
def translateSubstIsFun : {m n : ℕ} → (σ : Fin m → PATerm n) →
    IsFunRel paTheory (translateSubst σ)
  | 0, n, _ => .graph (.constNat (natVec n) 0)
  | _ + 1, _, σ => (translateSubstIsFun (fun i => σ i.succ)).pair (translateTermIsFun (σ 0))

/-! ### Internal substitution laws inside `RelProof paTheory` -/

def relCompGraphFst {Γ : RelTheory} {A B C : RType}
    (R : RPred (.prod A B)) {S : RPred (.prod A C)} (hS : IsFunRel Γ S) :
    RelEquiv Γ (.relComp (pairRel R S) (.graph (.fst B C))) R where
  mp := by
    let Y := RType.prod (.prod A B) (.prod B C)
    let aY : RMor Y A := .comp (.fst A B) (.fst (.prod A B) (.prod B C))
    let b1 : RMor Y B := .comp (.fst B C) (.snd (.prod A B) (.prod B C))
    let b2 : RMor Y B := .comp (.snd A B) (.fst (.prod A B) (.prod B C))
    have hR : MorEq (.comp (.pair (.fst A (.prod B C)) (.comp (.fst B C) (.snd A (.prod B C))))
        (.compLeft A (.prod B C) B)) (.pair aY b1) :=
      .trans (.pairComp _ _ _)
        (.pairCongr (.fstPair _ _) (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.sndPair _ _))))
    have hEq : MorEq (.comp (.prodL (.fst B C)) (.compRight A (.prod B C) B)) (.pair b1 b2) :=
      .trans (.prodLPair _ _ (.fst B C)) (.refl _)
    let qR : RPred (.prod Y B) := .pull (.pair (.comp aY (.fst Y B)) (.snd Y B)) R
    have hq1 : MorEq (.comp (.pair (.comp aY (.fst Y B)) (.snd Y B)) (.pair (.id Y) b1)) (.pair aY b1) :=
      .trans (.pairComp _ _ _)
        (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR aY)))
          (.sndPair _ _))
    have hq2 : MorEq (.comp (.pair (.comp aY (.fst Y B)) (.snd Y B)) (.pair (.id Y) b2)) (.fst (.prod A B) (.prod B C)) :=
      .trans (.pairComp _ _ _)
        (.trans (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR aY)))
            (.sndPair _ _))
          (.trans (.symm (.pairComp (.fst A B) (.snd A B) (.fst (.prod A B) (.prod B C))))
            (.trans (.compCongr (.pairEta A B) (.refl _)) (.compIdL _))))
    exact .existsIntro
      (.trans
        (.andIntro
          (.trans (.andElimR _ _)
            (.trans (.pullCompL _ (.prodL (.fst B C)) (.eq B))
              (.trans (.pullMorEq hEq (.eq B)) (eqSymmOn b1 b2))))
          (.trans (.andElimL _ _)
            (.trans (.pullMono _ (.andElimL _ _))
              (.trans (.pullCompL _ _ R)
                (.trans (.pullMorEq (.trans hR hq1.symm) R) (.pullCompR _ _ R))))))
        (.trans (eqSubstOn b2 b1 qR) (.trans (.pullCompL _ _ R) (.pullMorEq hq2 R))))
  mpr := by
    let hSC : RelProof Γ (.top (.prod A B)) (.existsFst (.pull (.prodL (.fst A B)) S)) :=
      .trans (.pullTopR (.fst A B))
        (.trans (.pullMono (.fst A B) hS.total) (.beckChevalleyExists (.fst A B) S))
    let step1 : RelProof Γ R
        (.existsFst (.and (.pull (.fst (.prod A B) C) R) (.pull (.prodL (.fst A B)) S))) :=
      .trans (.andIntro (.refl R) (.trans (.topIntro R) hSC)) (existsAndR R _).mp
    let Z := RType.prod (.prod A B) C
    let bc : RMor Z (.prod B C) := .pair (.comp (.snd A B) (.fst (.prod A B) C)) (.snd (.prod A B) C)
    let k : RMor Z (.prod (.prod A B) (.prod B C)) := .pair (.fst (.prod A B) C) bc
    have hR : MorEq (.comp (.pair (.fst A (.prod B C)) (.comp (.fst B C) (.snd A (.prod B C))))
        (.comp (.compLeft A (.prod B C) B) k)) (.fst (.prod A B) C) := by
      have h1 : MorEq (.comp (.compLeft A (.prod B C) B) k)
          (.pair (.comp (.fst A B) (.fst (.prod A B) C)) bc) :=
        .trans (.pairComp _ _ k) (.pairCongr (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.fstPair _ _))) (.sndPair _ _))
      exact .trans (.compCongr (.refl _) h1)
        (.trans (.pairComp _ _ _)
          (.trans (.pairCongr (.fstPair _ _)
              (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.sndPair _ _)) (.fstPair _ _))))
            (.trans (.symm (.pairComp (.fst A B) (.snd A B) (.fst (.prod A B) C)))
              (.trans (.compCongr (.pairEta A B) (.refl _)) (.compIdL _)))))
    have hS' : MorEq (.comp (.pair (.fst A (.prod B C)) (.comp (.snd B C) (.snd A (.prod B C))))
        (.comp (.compLeft A (.prod B C) B) k)) (.prodL (.fst A B)) := by
      have h1 : MorEq (.comp (.compLeft A (.prod B C) B) k)
          (.pair (.comp (.fst A B) (.fst (.prod A B) C)) bc) :=
        .trans (.pairComp _ _ k) (.pairCongr (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.fstPair _ _))) (.sndPair _ _))
      refine .trans (.compCongr (.refl _) h1) (.trans (.pairComp _ _ _) (.pairCongr (.fstPair _ _) ?_))
      exact .trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.sndPair _ _)) (.sndPair _ _))
    have hEq : MorEq (.comp (.prodL (.fst B C)) (.comp (.compRight A (.prod B C) B) k))
        (.pair (.comp (.snd A B) (.fst (.prod A B) C)) (.comp (.snd A B) (.fst (.prod A B) C))) := by
      have h1 : MorEq (.comp (.compRight A (.prod B C) B) k)
          (.pair bc (.comp (.snd A B) (.fst (.prod A B) C))) :=
        .trans (.pairComp _ _ k) (.pairCongr (.sndPair _ _)
          (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.fstPair _ _))))
      exact .trans (.compCongr (.refl _) h1) (.trans (.prodLPair _ _ (.fst B C)) (.pairCongr (.fstPair _ _) (.refl _)))
    let body := RPred.and (.pull (.compLeft A (.prod B C) B) (pairRel R S))
      (.pull (.compRight A (.prod B C) B) (.graph (.fst B C)))
    let dK : RelProof Γ (.and (.pull (.fst (.prod A B) C) R) (.pull (.prodL (.fst A B)) S))
        (.pull k body) :=
      .trans
        (.andIntro
          (.trans
            (.andIntro
              (.trans (.andElimL _ _) (.trans (.pullMorEq hR.symm R) (.pullCompR _ _ R)))
              (.trans (.andElimR _ _) (.trans (.pullMorEq hS'.symm S) (.pullCompR _ _ S))))
            (.trans (.pullAndL _ _ _) (.pullCompR k (.compLeft A (.prod B C) B) (pairRel R S))))
          (.trans (.topIntro _)
            (.trans (eqReflOf (.comp (.snd A B) (.fst (.prod A B) C)))
              (.trans (.pullMorEq hEq.symm (.eq B))
                (.trans (.pullCompR _ (.prodL (.fst B C)) (.eq B))
                  (.pullCompR k (.compRight A (.prod B C) B) (.graph (.fst B C))))))))
        (.pullAndL k _ _)
    exact .trans step1
      (.existsIntro
        (.trans dK
          (.trans (.pullMono k (.existsUnit body))
            (.trans (.pullCompL k (.fst (.prod A B) (.prod B C)) (.existsFst body))
              (.pullMorEq (.fstPair _ _) (.existsFst body))))))

def relCompGraphSnd {Γ : RelTheory} {A B C : RType}
    {R : RPred (.prod A B)} (hR : IsFunRel Γ R) (S : RPred (.prod A C)) :
    RelEquiv Γ (.relComp (pairRel R S) (.graph (.snd B C))) S where
  mp := by
    let Y := RType.prod (.prod A C) (.prod B C)
    let aY : RMor Y A := .comp (.fst A C) (.fst (.prod A C) (.prod B C))
    let c1 : RMor Y C := .comp (.snd B C) (.snd (.prod A C) (.prod B C))
    let c2 : RMor Y C := .comp (.snd A C) (.fst (.prod A C) (.prod B C))
    have hS : MorEq (.comp (.pair (.fst A (.prod B C)) (.comp (.snd B C) (.snd A (.prod B C))))
        (.compLeft A (.prod B C) C)) (.pair aY c1) :=
      .trans (.pairComp _ _ _)
        (.pairCongr (.fstPair _ _) (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.sndPair _ _))))
    have hEq : MorEq (.comp (.prodL (.snd B C)) (.compRight A (.prod B C) C)) (.pair c1 c2) :=
      .trans (.prodLPair _ _ (.snd B C)) (.refl _)
    let qS : RPred (.prod Y C) := .pull (.pair (.comp aY (.fst Y C)) (.snd Y C)) S
    have hq1 : MorEq (.comp (.pair (.comp aY (.fst Y C)) (.snd Y C)) (.pair (.id Y) c1)) (.pair aY c1) :=
      .trans (.pairComp _ _ _)
        (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR aY)))
          (.sndPair _ _))
    have hq2 : MorEq (.comp (.pair (.comp aY (.fst Y C)) (.snd Y C)) (.pair (.id Y) c2)) (.fst (.prod A C) (.prod B C)) :=
      .trans (.pairComp _ _ _)
        (.trans (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR aY)))
            (.sndPair _ _))
          (.trans (.symm (.pairComp (.fst A C) (.snd A C) (.fst (.prod A C) (.prod B C))))
            (.trans (.compCongr (.pairEta A C) (.refl _)) (.compIdL _))))
    exact .existsIntro
      (.trans
        (.andIntro
          (.trans (.andElimR _ _)
            (.trans (.pullCompL _ (.prodL (.snd B C)) (.eq C))
              (.trans (.pullMorEq hEq (.eq C)) (eqSymmOn c1 c2))))
          (.trans (.andElimL _ _)
            (.trans (.pullMono _ (.andElimR _ _))
              (.trans (.pullCompL _ _ S)
                (.trans (.pullMorEq (.trans hS hq1.symm) S) (.pullCompR _ _ S))))))
        (.trans (eqSubstOn c2 c1 qS) (.trans (.pullCompL _ _ S) (.pullMorEq hq2 S))))
  mpr := by
    let hRB : RelProof Γ (.top (.prod A C)) (.existsFst (.pull (.prodL (.fst A C)) R)) :=
      .trans (.pullTopR (.fst A C))
        (.trans (.pullMono (.fst A C) hR.total) (.beckChevalleyExists (.fst A C) R))
    let step1 : RelProof Γ S
        (.existsFst (.and (.pull (.fst (.prod A C) B) S) (.pull (.prodL (.fst A C)) R))) :=
      .trans (.andIntro (.refl S) (.trans (.topIntro S) hRB)) (existsAndR S _).mp
    let Z := RType.prod (.prod A C) B
    let bc : RMor Z (.prod B C) := .pair (.snd (.prod A C) B) (.comp (.snd A C) (.fst (.prod A C) B))
    let k : RMor Z (.prod (.prod A C) (.prod B C)) := .pair (.fst (.prod A C) B) bc
    have hR' : MorEq (.comp (.pair (.fst A (.prod B C)) (.comp (.fst B C) (.snd A (.prod B C))))
        (.comp (.compLeft A (.prod B C) C) k)) (.prodL (.fst A C)) := by
      have h1 : MorEq (.comp (.compLeft A (.prod B C) C) k)
          (.pair (.comp (.fst A C) (.fst (.prod A C) B)) bc) :=
        .trans (.pairComp _ _ k) (.pairCongr (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.fstPair _ _))) (.sndPair _ _))
      refine .trans (.compCongr (.refl _) h1) (.trans (.pairComp _ _ _) (.pairCongr (.fstPair _ _) ?_))
      exact .trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.sndPair _ _)) (.fstPair _ _))
    have hS : MorEq (.comp (.pair (.fst A (.prod B C)) (.comp (.snd B C) (.snd A (.prod B C))))
        (.comp (.compLeft A (.prod B C) C) k)) (.fst (.prod A C) B) := by
      have h1 : MorEq (.comp (.compLeft A (.prod B C) C) k)
          (.pair (.comp (.fst A C) (.fst (.prod A C) B)) bc) :=
        .trans (.pairComp _ _ k) (.pairCongr (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.fstPair _ _))) (.sndPair _ _))
      exact .trans (.compCongr (.refl _) h1)
        (.trans (.pairComp _ _ _)
          (.trans (.pairCongr (.fstPair _ _)
              (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.sndPair _ _)) (.sndPair _ _))))
            (.trans (.symm (.pairComp (.fst A C) (.snd A C) (.fst (.prod A C) B)))
              (.trans (.compCongr (.pairEta A C) (.refl _)) (.compIdL _)))))
    have hEq : MorEq (.comp (.prodL (.snd B C)) (.comp (.compRight A (.prod B C) C) k))
        (.pair (.comp (.snd A C) (.fst (.prod A C) B)) (.comp (.snd A C) (.fst (.prod A C) B))) := by
      have h1 : MorEq (.comp (.compRight A (.prod B C) C) k)
          (.pair bc (.comp (.snd A C) (.fst (.prod A C) B))) :=
        .trans (.pairComp _ _ k) (.pairCongr (.sndPair _ _)
          (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.fstPair _ _))))
      exact .trans (.compCongr (.refl _) h1) (.trans (.prodLPair _ _ (.snd B C)) (.pairCongr (.sndPair _ _) (.refl _)))
    let body := RPred.and (.pull (.compLeft A (.prod B C) C) (pairRel R S))
      (.pull (.compRight A (.prod B C) C) (.graph (.snd B C)))
    let dK : RelProof Γ (.and (.pull (.fst (.prod A C) B) S) (.pull (.prodL (.fst A C)) R))
        (.pull k body) :=
      .trans
        (.andIntro
          (.trans
            (.andIntro
              (.trans (.andElimR _ _) (.trans (.pullMorEq hR'.symm R) (.pullCompR _ _ R)))
              (.trans (.andElimL _ _) (.trans (.pullMorEq hS.symm S) (.pullCompR _ _ S))))
            (.trans (.pullAndL _ _ _) (.pullCompR k (.compLeft A (.prod B C) C) (pairRel R S))))
          (.trans (.topIntro _)
            (.trans (eqReflOf (.comp (.snd A C) (.fst (.prod A C) B)))
              (.trans (.pullMorEq hEq.symm (.eq C))
                (.trans (.pullCompR _ (.prodL (.snd B C)) (.eq C))
                  (.pullCompR k (.compRight A (.prod B C) C) (.graph (.snd B C))))))))
        (.pullAndL k _ _)
    exact .trans step1
      (.existsIntro
        (.trans dK
          (.trans (.pullMono k (.existsUnit body))
            (.trans (.pullCompL k (.fst (.prod A C) (.prod B C)) (.existsFst body))
              (.pullMorEq (.fstPair _ _) (.existsFst body))))))

def relCompGraphComp {Γ : RelTheory} {A B C : RType}
    (f : RMor A B) (g : RMor B C) :
    RelEquiv Γ (.relComp (.graph f) (.graph g)) (.graph (.comp g f)) where
  mp := by
    let Y := RType.prod (.prod A C) B
    let fA : RMor Y B := .comp f (.comp (.fst A C) (.fst (.prod A C) B))
    let bY : RMor Y B := .snd (.prod A C) B
    let cY : RMor Y C := .comp (.snd A C) (.fst (.prod A C) B)
    have h1 : MorEq (.comp (.prodL f) (.compLeft A B C)) (.pair fA bY) :=
      .prodLPair _ _ f
    have h2 : MorEq (.comp (.prodL g) (.compRight A B C)) (.pair (.comp g bY) cY) :=
      .prodLPair _ _ g
    have h3 : MorEq (.comp (.prodL (.comp g f)) (.fst (.prod A C) B)) (.pair (.comp g fA) cY) :=
      .trans (.pairComp _ _ _) (.pairCongr (.trans (.compAssoc _ _ _) (.compAssoc _ _ _)) (.refl _))
    exact .existsIntro
      (.trans
        (.andIntro
          (.trans (.andElimL _ _)
            (.trans (.pullCompL _ (.prodL f) (.eq B))
              (.trans (.pullMorEq h1 (.eq B)) (eqCongrOn g fA bY))))
          (.trans (.andElimR _ _)
            (.trans (.pullCompL _ (.prodL g) (.eq C)) (.pullMorEq h2 (.eq C)))))
        (.trans (eqTransOn (.comp g fA) (.comp g bY) cY)
          (.trans (.pullMorEq h3.symm (.eq C))
            (.pullCompR (.fst (.prod A C) B) (.prodL (.comp g f)) (.eq C)))))
  mpr := by
    let X := RType.prod A C
    let m : RMor X B := .comp f (.fst A C)
    let k : RMor X (.prod X B) := .pair (.id X) m
    have h1 : MorEq (.comp (.prodL f) (.comp (.compLeft A B C) k)) (.pair m m) :=
      .trans (.compCongr (.refl _) (.trans (.pairComp _ _ k)
          (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR _)))
            (.sndPair _ _))))
        (.prodLPair _ _ f)
    have h2 : MorEq (.comp (.prodL g) (.comp (.compRight A B C) k)) (.prodL (.comp g f)) :=
      .trans (.compCongr (.refl _) (.trans (.pairComp _ _ k)
          (.pairCongr (.sndPair _ _)
            (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR _))))))
        (.trans (.prodLPair _ _ g) (.pairCongr (.symm (.compAssoc g f (.fst A C))) (.refl _)))
    let body := RPred.and (.pull (.compLeft A B C) (.graph f)) (.pull (.compRight A B C) (.graph g))
    exact .trans
      (.andIntro
        (.trans (.topIntro _)
          (.trans (eqReflOf m)
            (.trans (.pullMorEq h1.symm (.eq B))
              (.trans (.pullCompR _ (.prodL f) (.eq B)) (.pullCompR k _ (.graph f))))))
        (.trans (.pullMorEq h2.symm (.eq C))
          (.trans (.pullCompR _ (.prodL g) (.eq C)) (.pullCompR k _ (.graph g)))))
      (.trans (.pullAndL k _ _) (.existsLift m body))

def relCompConstNat {Γ : RelTheory} {A B : RType}
    {R : RPred (.prod A B)} (hR : IsFunRel Γ R) (k : ℕ) :
    RelEquiv Γ (.relComp R (.graph (.constNat B k))) (.graph (.constNat A k)) where
  mp := by
    have h1 : MorEq (.comp (.prodL (.constNat B k)) (.compRight A B .nat))
        (.comp (.prodL (.constNat A k)) (.fst (.prod A .nat) B)) :=
      .trans (.prodLPair _ _ (.constNat B k))
        (.trans (.pairCongr (.constComp k _) (.refl _))
          (.symm (.trans (.pairComp _ _ _) (.pairCongr (.trans (.compAssoc _ _ _) (.constComp k _)) (.refl _)))))
    exact .existsIntro
      (.trans (.andElimR _ _)
        (.trans (.pullCompL _ (.prodL (.constNat B k)) (.eq .nat))
          (.trans (.pullMorEq h1 (.eq .nat)) (.pullCompR (.fst (.prod A .nat) B) _ (.eq .nat)))))
  mpr := by
    let hRB : RelProof Γ (.top (.prod A .nat)) (.existsFst (.pull (.prodL (.fst A .nat)) R)) :=
      .trans (.pullTopR (.fst A .nat))
        (.trans (.pullMono (.fst A .nat) hR.total) (.beckChevalleyExists (.fst A .nat) R))
    have h1 : MorEq (.comp (.prodL (.constNat B k)) (.compRight A B .nat))
        (.comp (.prodL (.constNat A k)) (.fst (.prod A .nat) B)) :=
      .trans (.prodLPair _ _ (.constNat B k))
        (.trans (.pairCongr (.constComp k _) (.refl _))
          (.symm (.trans (.pairComp _ _ _) (.pairCongr (.trans (.compAssoc _ _ _) (.constComp k _)) (.refl _)))))
    have hL : MorEq (.compLeft A B .nat) (.prodL (.fst A .nat)) := .refl _
    exact .trans (.andIntro (.refl _) (.trans (.topIntro _) hRB))
      (.trans (existsAndR _ _).mp
        (.existsMono
          (.andIntro
            (.trans (.andElimR _ _) (.pullMorEq hL.symm R))
            (.trans (.andElimL _ _)
              (.trans (.pullCompL _ (.prodL (.constNat A k)) (.eq .nat))
                (.trans (.pullMorEq h1.symm (.eq .nat))
                  (.pullCompR (.compRight A B .nat) (.prodL (.constNat B k)) (.eq .nat))))))))

def relCompGraphPullL {Γ : RelTheory} {A' A B : RType}
    (m : RMor A' A) (R : RPred (.prod A B)) :
    RelEquiv Γ (.relComp (.graph m) R) (.pull (.prodL m) R) where
  mp := by
    let Y := RType.prod (.prod A' B) A
    let mA : RMor Y A := .comp m (.comp (.fst A' B) (.fst (.prod A' B) A))
    let aY : RMor Y A := .snd (.prod A' B) A
    let bY : RMor Y B := .comp (.snd A' B) (.fst (.prod A' B) A)
    have hEq : MorEq (.comp (.prodL m) (.compLeft A' A B)) (.pair mA aY) :=
      .prodLPair _ _ m
    have hR2 : MorEq (.compRight A' A B) (.pair aY bY) := .refl _
    have hR1 : MorEq (.comp (.prodL m) (.fst (.prod A' B) A)) (.pair mA bY) :=
      .trans (.pairComp _ _ _) (.pairCongr (.compAssoc _ _ _) (.refl _))
    let qR : RPred (.prod Y A) := .pull (.pair (.snd Y A) (.comp bY (.fst Y A))) R
    have hq2 : MorEq (.comp (.pair (.snd Y A) (.comp bY (.fst Y A))) (.pair (.id Y) aY)) (.pair aY bY) :=
      .trans (.pairComp _ _ _)
        (.pairCongr (.sndPair _ _)
          (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR bY))))
    have hq1 : MorEq (.comp (.pair (.snd Y A) (.comp bY (.fst Y A))) (.pair (.id Y) mA)) (.pair mA bY) :=
      .trans (.pairComp _ _ _)
        (.pairCongr (.sndPair _ _)
          (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR bY))))
    exact .existsIntro
      (.trans
        (.andIntro
          (.trans (.andElimL _ _) (.trans (.pullCompL _ (.prodL m) (.eq A)) (.pullMorEq hEq (.eq A))))
          (.trans (.andElimR _ _) (.trans (.pullMorEq (.trans hR2 hq2.symm) R) (.pullCompR _ _ R))))
        (.trans (eqSubstOn mA aY qR)
          (.trans (.pullCompL _ _ R)
            (.trans (.pullMorEq (.trans hq1 hR1.symm) R) (.pullCompR (.fst (.prod A' B) A) _ R)))))
  mpr := by
    let X := RType.prod A' B
    let wit : RMor X A := .comp m (.fst A' B)
    let k : RMor X (.prod X A) := .pair (.id X) wit
    have hEq : MorEq (.comp (.prodL m) (.comp (.compLeft A' A B) k)) (.pair wit wit) :=
      .trans (.compCongr (.refl _) (.trans (.pairComp _ _ k)
          (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR _)))
            (.sndPair _ _))))
        (.prodLPair _ _ m)
    have hR : MorEq (.comp (.compRight A' A B) k) (.prodL m) :=
      .trans (.pairComp _ _ k)
        (.pairCongr (.sndPair _ _)
          (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR _))))
    let body := RPred.and (.pull (.compLeft A' A B) (.graph m)) (.pull (.compRight A' A B) R)
    exact .trans
      (.andIntro
        (.trans (.topIntro _)
          (.trans (eqReflOf wit)
            (.trans (.pullMorEq hEq.symm (.eq A))
              (.trans (.pullCompR _ (.prodL m) (.eq A)) (.pullCompR k _ (.graph m))))))
        (.trans (.pullMorEq hR.symm R) (.pullCompR k (.compRight A' A B) R)))
      (.trans (.pullAndL k _ _) (.existsLift wit body))

def translateSubstProjVar : {m n : ℕ} → (σ : Fin m → PATerm n) → (i : Fin m) →
    RelEquiv paTheory (.relComp (translateSubst σ) (.graph (projVar m i))) (translateTerm (σ i))
  | 0, _, _, i => i.elim0
  | m + 1, n, σ, i => by
    refine Fin.cases ?_ ?_ i
    · exact relCompGraphSnd (translateSubstIsFun (fun j => σ j.succ)) (translateTerm (σ 0))
    · intro j
      exact .trans
        (.trans
          (relCompCongr (.refl _) (relCompGraphComp (.fst (natVec m) .nat) (projVar m j)).symm)
          (relCompAssoc (translateSubst σ) (.graph (.fst (natVec m) .nat)) (.graph (projVar m j))).symm)
        (.trans
          (relCompCongr (relCompGraphFst (translateSubst (fun k => σ k.succ)) (translateTermIsFun (σ 0))) (.refl _))
          (translateSubstProjVar (fun k => σ k.succ) j))

/-- **Internal term substitution theorem in `RelProof paTheory`:**
`translateTerm (substTerm σ t) ↔ translateSubst σ ; translateTerm t`. -/
def translateTermSubst {m n : ℕ} (σ : Fin m → PATerm n) : (t : PATerm m) →
    RelEquiv paTheory (translateTerm (substTerm σ t)) (.relComp (translateSubst σ) (translateTerm t))
  | .var i => (translateSubstProjVar σ i).symm
  | .zero => (relCompConstNat (translateSubstIsFun σ) 0).symm
  | .succ t =>
    .trans (relCompCongr (translateTermSubst σ t) (.refl _))
      (relCompAssoc (translateSubst σ) (translateTerm t) (.graph .succ))
  | .add t₁ t₂ =>
    .trans (relCompCongr (pairRelCongr (translateTermSubst σ t₁) (translateTermSubst σ t₂)) (.refl _))
      (.trans (relCompCongr (relCompPairRel (translateSubstIsFun σ) _ _).symm (.refl _))
        (relCompAssoc (translateSubst σ) _ addRel))
  | .mul t₁ t₂ =>
    .trans (relCompCongr (pairRelCongr (translateTermSubst σ t₁) (translateTermSubst σ t₂)) (.refl _))
      (.trans (relCompCongr (relCompPairRel (translateSubstIsFun σ) _ _).symm (.refl _))
        (relCompAssoc (translateSubst σ) _ mulRel))

/-- Weakening a term corresponds directly to pulling back along `fst (natVec n) .nat`. -/
def translateTermWk {n : ℕ} : (t : PATerm n) →
    RelEquiv paTheory (translateTerm (wkTerm t)) (.pull (.prodL (.fst (natVec n) .nat)) (translateTerm t))
  | .var i =>
    .trans (relCompGraphComp (.fst (natVec n) .nat) (projVar n i)).symm
      (relCompGraphPullL (.fst (natVec n) .nat) (.graph (projVar n i)))
  | .zero =>
    have h : MorEq (.comp (.constNat (natVec n) 0) (.fst (natVec n) .nat))
        (.constNat (.prod (natVec n) .nat) 0) := .constComp 0 _
    have hG : MorEq (.comp (.prodL (.constNat (natVec n) 0)) (.prodL (.fst (natVec n) .nat)))
        (.prodL (.constNat (.prod (natVec n) .nat) 0)) :=
      .trans (.prodLComp _ _) (.pairCongr (.compCongr h (.refl _)) (.refl _))
    ⟨.trans (.pullMorEq hG.symm (.eq .nat)) (.pullCompR (.prodL (.fst (natVec n) .nat)) _ (.eq .nat)),
     .trans (.pullCompL (.prodL (.fst (natVec n) .nat)) _ (.eq .nat)) (.pullMorEq hG (.eq .nat))⟩
  | .succ t =>
    .trans (relCompCongr (translateTermWk t) (.refl _))
      (.trans (relCompCongr (relCompGraphPullL (.fst (natVec n) .nat) (translateTerm t)).symm (.refl _))
        (.trans (relCompAssoc (.graph (.fst (natVec n) .nat)) (translateTerm t) (.graph .succ))
          (relCompGraphPullL (.fst (natVec n) .nat) (.relComp (translateTerm t) (.graph .succ)))))
  | .add t₁ t₂ =>
    .trans (relCompCongr (pairRelCongr (translateTermWk t₁) (translateTermWk t₂)) (.refl _))
      (.trans (relCompCongr (pairRelCongr
          (relCompGraphPullL (.fst (natVec n) .nat) (translateTerm t₁)).symm
          (relCompGraphPullL (.fst (natVec n) .nat) (translateTerm t₂)).symm) (.refl _))
        (.trans (relCompCongr (relCompPairRel (.graph (.fst (natVec n) .nat)) _ _).symm (.refl _))
          (.trans (relCompAssoc (.graph (.fst (natVec n) .nat)) _ addRel)
            (relCompGraphPullL (.fst (natVec n) .nat) _))))
  | .mul t₁ t₂ =>
    .trans (relCompCongr (pairRelCongr (translateTermWk t₁) (translateTermWk t₂)) (.refl _))
      (.trans (relCompCongr (pairRelCongr
          (relCompGraphPullL (.fst (natVec n) .nat) (translateTerm t₁)).symm
          (relCompGraphPullL (.fst (natVec n) .nat) (translateTerm t₂)).symm) (.refl _))
        (.trans (relCompCongr (relCompPairRel (.graph (.fst (natVec n) .nat)) _ _).symm (.refl _))
          (.trans (relCompAssoc (.graph (.fst (natVec n) .nat)) _ mulRel)
            (relCompGraphPullL (.fst (natVec n) .nat) _))))

def translateSubstWk : {m n : ℕ} → (σ : Fin m → PATerm n) →
    RelEquiv paTheory (translateSubst (fun i => wkTerm (σ i)))
      (.pull (.prodL (.fst (natVec n) .nat)) (translateSubst σ))
  | 0, n, _ =>
    have h : MorEq (.comp (.constNat (natVec n) 0) (.fst (natVec n) .nat))
        (.constNat (.prod (natVec n) .nat) 0) := .constComp 0 _
    have hG : MorEq (.comp (.prodL (.constNat (natVec n) 0)) (.prodL (.fst (natVec n) .nat)))
        (.prodL (.constNat (.prod (natVec n) .nat) 0)) :=
      .trans (.prodLComp _ _) (.pairCongr (.compCongr h (.refl _)) (.refl _))
    ⟨.trans (.pullMorEq hG.symm (.eq .nat)) (.pullCompR (.prodL (.fst (natVec n) .nat)) _ (.eq .nat)),
     .trans (.pullCompL (.prodL (.fst (natVec n) .nat)) _ (.eq .nat)) (.pullMorEq hG (.eq .nat))⟩
  | _ + 1, n, σ =>
    .trans (pairRelCongr (translateSubstWk (fun i => σ i.succ)) (translateTermWk (σ 0)))
      (.trans (pairRelCongr
          (relCompGraphPullL (.fst (natVec n) .nat) _).symm
          (relCompGraphPullL (.fst (natVec n) .nat) _).symm)
        (.trans (relCompPairRel (.graph (.fst (natVec n) .nat)) _ _).symm
          (relCompGraphPullL (.fst (natVec n) .nat) _)))

def translateSubstLiftSubst {m n : ℕ} (σ : Fin m → PATerm n) :
    RelEquiv paTheory (translateSubst (liftSubst σ)) (liftRel (translateSubst σ) .nat) :=
  pairRelCongr (translateSubstWk σ) (.refl _)

/-- **Internal formula substitution theorem in `RelProof paTheory`:**
for every parallel substitution `σ : Fin m → PATerm n` and formula `φ : PAForm m`,
`translateForm (substForm σ φ) ↔ relImg (translateSubst σ) (translateForm φ)`. -/
def translateFormSubst : {m n : ℕ} → (σ : Fin m → PATerm n) → (φ : PAForm m) →
    RelEquiv paTheory (translateForm (substForm σ φ))
      (relImg (translateSubst σ) (translateForm φ))
  | _, _, σ, .eq t₁ t₂ =>
    .trans (relImgCongr (pairRelCongr (translateTermSubst σ t₁) (translateTermSubst σ t₂)) (.refl _))
      (.trans (relImgCongr (relCompPairRel (translateSubstIsFun σ) _ _).symm (.refl _))
        (relImgComp (translateSubst σ) (pairRel (translateTerm t₁) (translateTerm t₂)) (.eq .nat)).symm)
  | _, _, σ, .bot => (relImgBot (translateSubst σ)).symm
  | _, _, σ, .impl φ ψ =>
    .trans ((translateFormSubst σ φ).implCongr (translateFormSubst σ ψ))
      (relImgImpl (translateSubstIsFun σ) (translateForm φ) (translateForm ψ)).symm
  | _, _, σ, .all φ =>
    .trans (.forallCongr (.trans (translateFormSubst (liftSubst σ) φ)
        (relImgCongr (translateSubstLiftSubst σ) (.refl _))))
      (relImgForall (translateSubstIsFun σ) (translateForm φ)).symm

/-- Identity substitution `idSubst n : Fin n → PATerm n`. -/
def idSubst (n : ℕ) : Fin n → PATerm n := fun i => .var i

/-- `translateSubst (idSubst n)` is equivalent to `.graph (.id (natVec n))` for `n ≥ 1`,
and on `PAForm n` we always have `relImg (translateSubst (idSubst n)) (translateForm φ) ↔ translateForm φ`! -/
theorem translateForm_idSubst {n : ℕ} (φ : PAForm n) :
    substForm (idSubst n) φ = φ := by
  have hterm : ∀ {k} (t : PATerm k), substTerm (idSubst k) t = t := by
    intro k t
    induction t with
    | var _ => rfl
    | zero => rfl
    | succ _ ih => exact congrArg PATerm.succ ih
    | add _ _ ih₁ ih₂ => exact congrArg₂ PATerm.add ih₁ ih₂
    | mul _ _ ih₁ ih₂ => exact congrArg₂ PATerm.mul ih₁ ih₂
  have hlift : ∀ k, liftSubst (idSubst k) = idSubst (k + 1) := by
    intro k; funext i; refine Fin.cases rfl (fun _ => rfl) i
  induction φ with
  | eq t₁ t₂ => exact congrArg₂ PAForm.eq (hterm t₁) (hterm t₂)
  | bot => rfl
  | impl _ _ ih₁ ih₂ => exact congrArg₂ PAForm.impl ih₁ ih₂
  | all _ ih => rw [substForm, hlift, ih]

/-- `relImg (translateSubst (idSubst n)) (translateForm φ) ↔ translateForm φ` inside `RelProof paTheory`. -/
def relImgIdSubst {n : ℕ} (φ : PAForm n) :
    RelEquiv paTheory (relImg (translateSubst (idSubst n)) (translateForm φ)) (translateForm φ) :=
  (translateFormSubst (idSubst n) φ).symm.trans (by rw [translateForm_idSubst φ]; exact .refl _)

/-! ## Helper: ignoring the dummy `natVec 0` coordinate & specialized substitution lemmas -/

/-- Morphism replacing the dummy `natVec 0` coordinate with `0` inside `natVec n`. -/
def zeroDummy : (n : ℕ) → RMor (natVec n) (natVec n)
  | 0 => .constNat .nat 0
  | n + 1 => .prodL (zeroDummy n)

def translateSubstIdSubstEq : (n : ℕ) →
    RelEquiv paTheory (translateSubst (idSubst n)) (.graph (zeroDummy n))
  | 0 => .refl _
  | n + 1 => by
    -- `pairRel (translateSubst (wkSubst n)) (graph (snd (natVec n) .nat))`
    -- `translateSubst (wkSubst n) ↔ pull (prodL (fst _ .nat)) (translateSubst (idSubst n))`
    -- `↔ pull (prodL (fst _ .nat)) (graph (zeroDummy n))`
    -- `↔ graph (comp (zeroDummy n) (fst _ .nat))`!
    -- And `pairRel (graph f) (graph g) ↔ graph (pair f g)`!
    have hWk : RelEquiv paTheory (translateSubst (fun i : Fin n => (idSubst (n + 1)) i.succ))
        (.pull (.prodL (.fst (natVec n) .nat)) (translateSubst (idSubst n))) :=
      translateSubstWk (idSubst n)
    have hG1 : RelEquiv paTheory (.pull (.prodL (.fst (natVec n) .nat)) (.graph (zeroDummy n)))
        (.graph (.comp (zeroDummy n) (.fst (natVec n) .nat))) :=
      .trans (relCompGraphPullL (.fst (natVec n) .nat) (.graph (zeroDummy n))).symm
        (relCompGraphComp (.fst (natVec n) .nat) (zeroDummy n))
    have hPairGraph : ∀ {A B C : RType} (f : RMor A B) (g : RMor A C),
        RelEquiv paTheory (pairRel (.graph f) (.graph g)) (.graph (.pair f g)) := by
      intro A B C f g
      refine ⟨?_, ?_⟩
      · let mL : RMor (.prod A (.prod B C)) (.prod B B) :=
          .pair (.comp f (.fst A (.prod B C))) (.comp (.fst B C) (.snd A (.prod B C)))
        let mR : RMor (.prod A (.prod B C)) (.prod C C) :=
          .pair (.comp g (.fst A (.prod B C))) (.comp (.snd B C) (.snd A (.prod B C)))
        have h1 : MorEq (.comp (.prodL f) (.pair (.fst A (.prod B C)) (.comp (.fst B C) (.snd A (.prod B C))))) mL :=
          .prodLPair _ _ f
        have h2 : MorEq (.comp (.prodL g) (.pair (.fst A (.prod B C)) (.comp (.snd B C) (.snd A (.prod B C))))) mR :=
          .prodLPair _ _ g
        have hEqL : MorEq (.comp (.eqProdL B C) (.prodL (.pair f g))) mL :=
          .trans (.pairComp _ _ _)
            (.pairCongr
              (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstProdL _))
                (.trans (.symm (.compAssoc _ _ _)) (.compCongr (.fstPair f g) (.refl _)))))
              (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.sndProdL _))))
        have hEqR : MorEq (.comp (.eqProdR B C) (.prodL (.pair f g))) mR :=
          .trans (.pairComp _ _ _)
            (.pairCongr
              (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstProdL _))
                (.trans (.symm (.compAssoc _ _ _)) (.compCongr (.sndPair f g) (.refl _)))))
              (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.sndProdL _))))
        exact .trans
          (.andMono
            (.trans (.pullCompL _ (.prodL f) (.eq B)) (.trans (.pullMorEq (.trans h1 hEqL.symm) (.eq B)) (.pullCompR _ _ (.eq B))))
            (.trans (.pullCompL _ (.prodL g) (.eq C)) (.trans (.pullMorEq (.trans h2 hEqR.symm) (.eq C)) (.pullCompR _ _ (.eq C)))))
          (.trans (.pullAndL _ _ _) (.pullMono _ (.eqProd B C)))
      · let mL : RMor (.prod A (.prod B C)) (.prod B B) :=
          .pair (.comp f (.fst A (.prod B C))) (.comp (.fst B C) (.snd A (.prod B C)))
        let mR : RMor (.prod A (.prod B C)) (.prod C C) :=
          .pair (.comp g (.fst A (.prod B C))) (.comp (.snd B C) (.snd A (.prod B C)))
        have h1 : MorEq (.comp (.prodL f) (.pair (.fst A (.prod B C)) (.comp (.fst B C) (.snd A (.prod B C))))) mL :=
          .prodLPair _ _ f
        have h2 : MorEq (.comp (.prodL g) (.pair (.fst A (.prod B C)) (.comp (.snd B C) (.snd A (.prod B C))))) mR :=
          .prodLPair _ _ g
        let dFst : RelProof paTheory (.pull (.prodL (.pair f g)) (.eq (.prod B C))) (.pull mL (.eq B)) :=
          eqCongrOn (.fst B C) (.comp (.pair f g) (.fst A (.prod B C))) (.snd A (.prod B C))
          |> fun h => .trans h (.pullMorEq (.pairCongr
              (.trans (.symm (.compAssoc _ _ _)) (.compCongr (.fstPair f g) (.refl _))) (.refl _)) (.eq B))
        let dSnd : RelProof paTheory (.pull (.prodL (.pair f g)) (.eq (.prod B C))) (.pull mR (.eq C)) :=
          eqCongrOn (.snd B C) (.comp (.pair f g) (.fst A (.prod B C))) (.snd A (.prod B C))
          |> fun h => .trans h (.pullMorEq (.pairCongr
              (.trans (.symm (.compAssoc _ _ _)) (.compCongr (.sndPair f g) (.refl _))) (.refl _)) (.eq C))
        exact .andIntro
          (.trans dFst (.trans (.pullMorEq h1.symm (.eq B)) (.pullCompR _ (.prodL f) (.eq B))))
          (.trans dSnd (.trans (.pullMorEq h2.symm (.eq C)) (.pullCompR _ (.prodL g) (.eq C))))
    exact .trans
      (pairRelCongr (.trans hWk (.trans ((translateSubstIdSubstEq n).pullCongr _) hG1)) (.refl _))
      (hPairGraph (.comp (zeroDummy n) (.fst (natVec n) .nat)) (.snd (natVec n) .nat))

/-- Pulling back a translated formula along `zeroDummy n` does nothing (`pull (zeroDummy n) P ↔ P`). -/
def pullZeroDummyForm {n : ℕ} (φ : PAForm n) :
    RelEquiv paTheory (.pull (zeroDummy n) (translateForm φ)) (translateForm φ) :=
  .trans (relImgGraph (zeroDummy n) (translateForm φ)).symm
    (.trans (relImgCongr (translateSubstIdSubstEq n).symm (.refl _)) (relImgIdSubst φ))

/-- Clean equivalence for single-variable substitution `substForm0 t φ`:
`translateForm (substForm0 t φ) ↔ ∃ y, translateTerm t (v, y) ∧ translateForm φ (v, y)`! -/
def translateFormSubst0 {n : ℕ} (t : PATerm n) (φ : PAForm (n + 1)) :
    RelEquiv paTheory (translateForm (substForm0 t φ))
      (.existsFst (.and (translateTerm t) (translateForm φ))) := by
  -- Step 1: `translateForm (substForm0 t φ) ↔ relImg (pairRel (graph (zeroDummy n)) (translateTerm t)) (translateForm φ)`
  let e1 : RelEquiv paTheory (translateForm (substForm0 t φ))
      (relImg (pairRel (.graph (zeroDummy n)) (translateTerm t)) (translateForm φ)) :=
    .trans (translateFormSubst (subst0 t) φ)
      (relImgCongr (pairRelCongr (translateSubstIdSubstEq n) (.refl _)) (.refl _))
  -- Step 2: `relImg (pairRel (graph f) R) P ↔ ∃ y, R(v, y) ∧ pull (prodL f) P (v, y)`!
  -- Here `prodL (zeroDummy n) = zeroDummy (n + 1)`, and `pull (zeroDummy (n + 1)) (translateForm φ) ↔ translateForm φ`!
  let e2 : RelEquiv paTheory
      (relImg (pairRel (.graph (zeroDummy n)) (translateTerm t)) (translateForm φ))
      (.existsFst (.and (translateTerm t) (.pull (zeroDummy (n + 1)) (translateForm φ)))) := by
    let f := zeroDummy n
    let R := translateTerm t
    let P := translateForm φ
    let A := natVec n
    refine ⟨?_, ?_⟩
    · let body := RPred.and (pairRel (.graph f) R) (.pull (.snd A (.prod A .nat)) P)
      let Y := RType.prod (.prod A A) .nat
      let fA : RMor Y A := .comp f (.comp (.fst A A) (.fst (.prod A A) .nat))
      let a2 : RMor Y A := .comp (.snd A A) (.fst (.prod A A) .nat)
      let yY : RMor Y .nat := .snd (.prod A A) .nat
      let rA := RMor.assocR A A .nat
      have hEq : MorEq (.comp (.prodL f)
          (.comp (.pair (.fst A (.prod A .nat)) (.comp (.fst A .nat) (.snd A (.prod A .nat)))) rA))
          (.pair fA a2) := by
        have h1 : MorEq (.comp (.pair (.fst A (.prod A .nat)) (.comp (.fst A .nat) (.snd A (.prod A .nat)))) rA)
            (.fst (.prod A A) .nat) :=
          .trans (.pairComp _ _ rA)
            (.trans (.pairCongr (.fstPair _ _)
                (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.sndPair _ _)) (.fstPair _ _))))
              (.trans (.symm (.pairComp _ _ _)) (.trans (.compCongr (.pairEta A A) (.refl _)) (.compIdL _))))
        exact .trans (.compCongr (.refl _) h1) (.trans (.pairComp _ _ _) (.pairCongr (.compAssoc _ _ _) (.refl _)))
      have hR : MorEq (.comp (.pair (.fst A (.prod A .nat)) (.comp (.snd A .nat) (.snd A (.prod A .nat)))) rA)
          (.prodL (.fst A A)) :=
        .trans (.pairComp _ _ rA)
          (.pairCongr (.fstPair _ _)
            (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.sndPair _ _)) (.sndPair _ _))))
      have hP2 : MorEq (.comp (.snd A (.prod A .nat)) rA) (.pair a2 yY) := .sndPair _ _
      have hP1 : MorEq (.comp (zeroDummy (n + 1)) (.prodL (.fst A A))) (.pair fA yY) :=
        .trans (.prodLComp f (.fst A A)) (.pairCongr (.compAssoc _ _ _) (.refl _))
      let qP : RPred (.prod Y A) := .pull (.pair (.snd Y A) (.comp yY (.fst Y A))) P
      have hq2 : MorEq (.comp (.pair (.snd Y A) (.comp yY (.fst Y A))) (.pair (.id Y) a2)) (.pair a2 yY) :=
        .trans (.pairComp _ _ _)
          (.pairCongr (.sndPair _ _)
            (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR yY))))
      have hq1 : MorEq (.comp (.pair (.snd Y A) (.comp yY (.fst Y A))) (.pair (.id Y) fA)) (.pair fA yY) :=
        .trans (.pairComp _ _ _)
          (.pairCongr (.sndPair _ _)
            (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR yY))))
      let dEq : RelProof paTheory (.pull rA body) (.pull (.pair fA a2) (.eq A)) :=
        .trans (.pullMono rA (.trans (.andElimL _ _) (.andElimL _ _)))
          (.trans (.pullCompL rA _ _) (.trans (.pullCompL _ (.prodL f) (.eq A)) (.pullMorEq hEq (.eq A))))
      let dR : RelProof paTheory (.pull rA body) (.pull (.prodL (.fst A A)) R) :=
        .trans (.pullMono rA (.trans (.andElimL _ _) (.andElimR _ _)))
          (.trans (.pullCompL rA _ R) (.pullMorEq hR R))
      let dP : RelProof paTheory (.pull rA body) (.pull (.prodL (.fst A A)) (.pull (zeroDummy (n + 1)) P)) :=
        .trans
          (.andIntro dEq
            (.trans (.pullMono rA (.andElimR _ _))
              (.trans (.pullCompL rA (.snd A (.prod A .nat)) P)
                (.trans (.pullMorEq (.trans hP2 hq2.symm) P) (.pullCompR _ _ P)))))
          (.trans (eqSubstOn fA a2 qP)
            (.trans (.pullCompL _ _ P)
              (.trans (.pullMorEq (.trans hq1 hP1.symm) P) (.pullCompR (.prodL (.fst A A)) _ P))))
      exact .trans (existsPairEquiv body).mp
        (.existsIntro
          (.trans (.existsMono (.trans (.andIntro dR dP) (.pullAndL (.prodL (.fst A A)) R _)))
            (.beckChevalleyExistsL (.fst A A) _)))
    · let Z := RType.prod A .nat
      let k : RMor Z (.prod A (.prod A .nat)) := .pair (.fst A .nat) (.pair (.comp f (.fst A .nat)) (.snd A .nat))
      let body := RPred.and (pairRel (.graph f) R) (.pull (.snd A (.prod A .nat)) P)
      have hEq : MorEq (.comp (.prodL f)
          (.comp (.pair (.fst A (.prod A .nat)) (.comp (.fst A .nat) (.snd A (.prod A .nat)))) k))
          (.pair (.comp f (.fst A .nat)) (.comp f (.fst A .nat))) :=
        .trans (.compCongr (.refl _) (.trans (.pairComp _ _ k)
            (.pairCongr (.fstPair _ _) (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.sndPair _ _)) (.fstPair _ _))))))
          (.prodLPair _ _ f)
      have hR : MorEq (.comp (.pair (.fst A (.prod A .nat)) (.comp (.snd A .nat) (.snd A (.prod A .nat)))) k)
          (.id Z) :=
        .trans (.pairComp _ _ k)
          (.trans (.pairCongr (.fstPair _ _) (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.sndPair _ _)) (.sndPair _ _))))
            (.pairEta A .nat))
      have hP : MorEq (.comp (.snd A (.prod A .nat)) k) (zeroDummy (n + 1)) := .sndPair _ _
      let dK : RelProof paTheory (.and R (.pull (zeroDummy (n + 1)) P)) (.pull k body) :=
        .trans
          (.andIntro
            (.trans
              (.andIntro
                (.trans (.topIntro _)
                  (.trans (eqReflOf (.comp f (.fst A .nat)))
                    (.trans (.pullMorEq hEq.symm (.eq A))
                      (.trans (.pullCompR _ (.prodL f) (.eq A)) (.pullCompR k _ (.graph f))))))
                (.trans (.andElimL _ _) (.trans (.pullIdR R) (.trans (.pullMorEq hR.symm R) (.pullCompR k _ R)))))
              (.pullAndL k _ _))
            (.trans (.andElimR _ _) (.trans (.pullMorEq hP.symm P) (.pullCompR k (.snd A (.prod A .nat)) P))))
          (.pullAndL k _ _)
      exact .existsIntro
        (.trans dK
          (.trans (.pullMono k (.existsUnit body))
            (.trans (.pullCompL k (.fst A (.prod A .nat)) (.existsFst body))
              (.pullMorEq (.fstPair _ _) (.existsFst body)))))
  exact .trans e1 (.trans e2 (.existsCongr (.andCongr (.refl _) (pullZeroDummyForm φ))))

/-- Clean equivalence for weakening a formula:
`translateForm (wkForm φ) ↔ pull (fst (natVec n) .nat) (translateForm φ)`. -/
def translateFormWk {n : ℕ} (φ : PAForm n) :
    RelEquiv paTheory (translateForm (wkForm φ))
      (.pull (.fst (natVec n) .nat) (translateForm φ)) :=
  have h1 : RelEquiv paTheory (translateSubst (wkSubst n))
      (.pull (.prodL (.fst (natVec n) .nat)) (.graph (zeroDummy n))) :=
    .trans (translateSubstWk (idSubst n)) ((translateSubstIdSubstEq n).pullCongr _)
  have h2 : RelEquiv paTheory (translateSubst (wkSubst n))
      (.graph (.comp (zeroDummy n) (.fst (natVec n) .nat))) :=
    .trans h1 (.trans (relCompGraphPullL (.fst (natVec n) .nat) (.graph (zeroDummy n))).symm
      (relCompGraphComp (.fst (natVec n) .nat) (zeroDummy n)))
  .trans (translateFormSubst (wkSubst n) φ)
    (.trans (relImgCongr h2 (.refl _))
      (.trans (relImgGraph (.comp (zeroDummy n) (.fst (natVec n) .nat)) (translateForm φ))
        (.trans (pullCompEquiv (.fst (natVec n) .nat) (zeroDummy n) (translateForm φ)).symm
          ((pullZeroDummyForm φ).pullCongr (.fst (natVec n) .nat)))))

/-- Clean equivalence for `substForm (succVar0 n) φ`:
`translateForm (substForm (succVar0 n) φ) ↔ pull (prodR succ) (translateForm φ)`. -/
def translateFormSuccVar0 {n : ℕ} (φ : PAForm (n + 1)) :
    RelEquiv paTheory (translateForm (substForm (succVar0 n) φ))
      (.pull (.prodR .succ) (translateForm φ)) := by
  let e1 := translateFormSubst (succVar0 n) φ
  -- `translateSubst (succVar0 n) = pairRel (translateSubst (wkSubst n)) (relComp (graph (snd _ .nat)) (graph succ))`
  -- `↔ pairRel (graph (comp (zeroDummy n) (fst _ .nat))) (graph (comp succ (snd _ .nat)))`
  -- `↔ graph (comp (zeroDummy (n + 1)) (prodR succ))`!
  have hL : RelEquiv paTheory (translateSubst (fun i : Fin n => (succVar0 n) i.succ))
      (.graph (.comp (zeroDummy n) (.fst (natVec n) .nat))) :=
    .trans (translateSubstWk (idSubst n))
      (.trans ((translateSubstIdSubstEq n).pullCongr _)
        (.trans (relCompGraphPullL (.fst (natVec n) .nat) (.graph (zeroDummy n))).symm
          (relCompGraphComp (.fst (natVec n) .nat) (zeroDummy n))))
  have hR : RelEquiv paTheory (translateTerm ((succVar0 n) 0))
      (.graph (.comp .succ (.snd (natVec n) .nat))) :=
    relCompGraphComp (.snd (natVec n) .nat) .succ
  have hPairGraph : ∀ {A B C : RType} (f : RMor A B) (g : RMor A C),
      RelEquiv paTheory (pairRel (.graph f) (.graph g)) (.graph (.pair f g)) := by
    intro A B C f g
    refine ⟨?_, ?_⟩
    · let mL : RMor (.prod A (.prod B C)) (.prod B B) :=
        .pair (.comp f (.fst A (.prod B C))) (.comp (.fst B C) (.snd A (.prod B C)))
      let mR : RMor (.prod A (.prod B C)) (.prod C C) :=
        .pair (.comp g (.fst A (.prod B C))) (.comp (.snd B C) (.snd A (.prod B C)))
      have h1 : MorEq (.comp (.prodL f) (.pair (.fst A (.prod B C)) (.comp (.fst B C) (.snd A (.prod B C))))) mL :=
        .prodLPair _ _ f
      have h2 : MorEq (.comp (.prodL g) (.pair (.fst A (.prod B C)) (.comp (.snd B C) (.snd A (.prod B C))))) mR :=
        .prodLPair _ _ g
      have hEqL : MorEq (.comp (.eqProdL B C) (.prodL (.pair f g))) mL :=
        .trans (.pairComp _ _ _)
          (.pairCongr
            (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstProdL _))
              (.trans (.symm (.compAssoc _ _ _)) (.compCongr (.fstPair f g) (.refl _)))))
            (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.sndProdL _))))
      have hEqR : MorEq (.comp (.eqProdR B C) (.prodL (.pair f g))) mR :=
        .trans (.pairComp _ _ _)
          (.pairCongr
            (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstProdL _))
              (.trans (.symm (.compAssoc _ _ _)) (.compCongr (.sndPair f g) (.refl _)))))
            (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.sndProdL _))))
      exact .trans
        (.andMono
          (.trans (.pullCompL _ (.prodL f) (.eq B)) (.trans (.pullMorEq (.trans h1 hEqL.symm) (.eq B)) (.pullCompR _ _ (.eq B))))
          (.trans (.pullCompL _ (.prodL g) (.eq C)) (.trans (.pullMorEq (.trans h2 hEqR.symm) (.eq C)) (.pullCompR _ _ (.eq C)))))
        (.trans (.pullAndL _ _ _) (.pullMono _ (.eqProd B C)))
    · let mL : RMor (.prod A (.prod B C)) (.prod B B) :=
        .pair (.comp f (.fst A (.prod B C))) (.comp (.fst B C) (.snd A (.prod B C)))
      let mR : RMor (.prod A (.prod B C)) (.prod C C) :=
        .pair (.comp g (.fst A (.prod B C))) (.comp (.snd B C) (.snd A (.prod B C)))
      have h1 : MorEq (.comp (.prodL f) (.pair (.fst A (.prod B C)) (.comp (.fst B C) (.snd A (.prod B C))))) mL :=
        .prodLPair _ _ f
      have h2 : MorEq (.comp (.prodL g) (.pair (.fst A (.prod B C)) (.comp (.snd B C) (.snd A (.prod B C))))) mR :=
        .prodLPair _ _ g
      let dFst : RelProof paTheory (.pull (.prodL (.pair f g)) (.eq (.prod B C))) (.pull mL (.eq B)) :=
        eqCongrOn (.fst B C) (.comp (.pair f g) (.fst A (.prod B C))) (.snd A (.prod B C))
        |> fun h => .trans h (.pullMorEq (.pairCongr
            (.trans (.symm (.compAssoc _ _ _)) (.compCongr (.fstPair f g) (.refl _))) (.refl _)) (.eq B))
      let dSnd : RelProof paTheory (.pull (.prodL (.pair f g)) (.eq (.prod B C))) (.pull mR (.eq C)) :=
        eqCongrOn (.snd B C) (.comp (.pair f g) (.fst A (.prod B C))) (.snd A (.prod B C))
        |> fun h => .trans h (.pullMorEq (.pairCongr
            (.trans (.symm (.compAssoc _ _ _)) (.compCongr (.sndPair f g) (.refl _))) (.refl _)) (.eq C))
      exact .andIntro
        (.trans dFst (.trans (.pullMorEq h1.symm (.eq B)) (.pullCompR _ (.prodL f) (.eq B))))
        (.trans dSnd (.trans (.pullMorEq h2.symm (.eq C)) (.pullCompR _ (.prodL g) (.eq C))))
  have hMor : MorEq (.pair (.comp (zeroDummy n) (.fst (natVec n) .nat)) (.comp .succ (.snd (natVec n) .nat)))
      (.comp (zeroDummy (n + 1)) (.prodR .succ)) :=
    .symm (.trans (.pairComp _ _ (.prodR .succ))
      (.pairCongr
        (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.fstProdR .succ)))
        (.sndProdR .succ)))
  exact .trans e1
    (.trans (relImgCongr (.trans (pairRelCongr hL hR) (hPairGraph _ _)) (.refl _))
      (.trans (relImgGraph _ (translateForm φ))
        (.trans (pullMorEqEquiv hMor (translateForm φ))
          (.trans (pullCompEquiv (.prodR .succ) (zeroDummy (n + 1)) (translateForm φ)).symm
            ((pullZeroDummyForm φ).pullCongr (.prodR .succ))))))

/-! ### Helper lemmas for arithmetic equality axioms in `RelProof paTheory` -/

/-- `translateForm (.eq t₁ t₂)` is equivalent to `∃ y, translateTerm t₁ ∧ translateTerm t₂`. -/
def eqFormIffExists {n : ℕ} (t₁ t₂ : PATerm n) :
    RelEquiv paTheory (translateForm (.eq t₁ t₂))
      (.existsFst (.and (translateTerm t₁) (translateTerm t₂))) where
  mp := by
    let A := natVec n
    let R₁ := translateTerm t₁
    let R₂ := translateTerm t₂
    let body := RPred.and (pairRel R₁ R₂) (.pull (.snd A (.prod .nat .nat)) (.eq .nat))
    let Y := RType.prod (.prod A .nat) .nat
    let aY : RMor Y A := .comp (.fst A .nat) (.fst (.prod A .nat) .nat)
    let y1 : RMor Y .nat := .comp (.snd A .nat) (.fst (.prod A .nat) .nat)
    let y2 : RMor Y .nat := .snd (.prod A .nat) .nat
    let rA := RMor.assocR A .nat .nat
    have hR1 : MorEq (.comp (.pair (.fst A (.prod .nat .nat)) (.comp (.fst .nat .nat) (.snd A (.prod .nat .nat)))) rA)
        (.fst (.prod A .nat) .nat) :=
      .trans (.pairComp _ _ rA)
        (.trans (.pairCongr (.fstPair _ _)
            (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.sndPair _ _)) (.fstPair _ _))))
          (.trans (.symm (.pairComp _ _ _)) (.trans (.compCongr (.pairEta A .nat) (.refl _)) (.compIdL _))))
    have hR2 : MorEq (.comp (.pair (.fst A (.prod .nat .nat)) (.comp (.snd .nat .nat) (.snd A (.prod .nat .nat)))) rA)
        (.pair aY y2) :=
      .trans (.pairComp _ _ rA)
        (.pairCongr (.fstPair _ _)
          (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.sndPair _ _)) (.sndPair _ _))))
    have hEq : MorEq (.comp (.snd A (.prod .nat .nat)) rA) (.pair y1 y2) := .sndPair _ _
    let qR2 : RPred (.prod Y .nat) := .pull (.pair (.comp aY (.fst Y .nat)) (.snd Y .nat)) R₂
    have hq2 : MorEq (.comp (.pair (.comp aY (.fst Y .nat)) (.snd Y .nat)) (.pair (.id Y) y2)) (.pair aY y2) :=
      .trans (.pairComp _ _ _)
        (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR aY)))
          (.sndPair _ _))
    have hq1 : MorEq (.comp (.pair (.comp aY (.fst Y .nat)) (.snd Y .nat)) (.pair (.id Y) y1)) (.fst (.prod A .nat) .nat) :=
      .trans (.pairComp _ _ _)
        (.trans (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR aY)))
            (.sndPair _ _))
          (.trans (.symm (.pairComp _ _ _)) (.trans (.compCongr (.pairEta A .nat) (.refl _)) (.compIdL _))))
    let dR1 : RelProof paTheory (.pull rA body) (.pull (.fst (.prod A .nat) .nat) R₁) :=
      .trans (.pullMono rA (.trans (.andElimL _ _) (.andElimL _ _)))
        (.trans (.pullCompL rA _ R₁) (.pullMorEq hR1 R₁))
    let dEq : RelProof paTheory (.pull rA body) (.pull (.pair y1 y2) (.eq .nat)) :=
      .trans (.pullMono rA (.andElimR _ _)) (.trans (.pullCompL rA _ (.eq .nat)) (.pullMorEq hEq (.eq .nat)))
    let dR2 : RelProof paTheory (.pull rA body) (.pull (.fst (.prod A .nat) .nat) R₂) :=
      .trans
        (.andIntro dEq
          (.trans (.pullMono rA (.trans (.andElimL _ _) (.andElimR _ _)))
            (.trans (.pullCompL rA _ R₂) (.trans (.pullMorEq (.trans hR2 hq2.symm) R₂) (.pullCompR _ _ R₂)))))
        (.trans (eqSubstOn y1 y2 qR2) (.trans (.pullCompL _ _ R₂) (.pullMorEq hq1 R₂)))
    exact .trans (existsPairEquiv body).mp
      (.existsMono (.existsIntro (.trans (.andIntro dR1 dR2) (.pullAndL (.fst (.prod A .nat) .nat) R₁ R₂))))
  mpr := by
    let A := natVec n
    let R₁ := translateTerm t₁
    let R₂ := translateTerm t₂
    let Z := RType.prod A .nat
    let k : RMor Z (.prod A (.prod .nat .nat)) := .pair (.fst A .nat) (.pair (.snd A .nat) (.snd A .nat))
    have hR1 : MorEq (.comp (.pair (.fst A (.prod .nat .nat)) (.comp (.fst .nat .nat) (.snd A (.prod .nat .nat)))) k)
        (.id Z) :=
      .trans (.pairComp _ _ k)
        (.trans (.pairCongr (.fstPair _ _) (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.sndPair _ _)) (.fstPair _ _))))
          (.pairEta A .nat))
    have hR2 : MorEq (.comp (.pair (.fst A (.prod .nat .nat)) (.comp (.snd .nat .nat) (.snd A (.prod .nat .nat)))) k)
        (.id Z) :=
      .trans (.pairComp _ _ k)
        (.trans (.pairCongr (.fstPair _ _) (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.sndPair _ _)) (.sndPair _ _))))
          (.pairEta A .nat))
    have hEq : MorEq (.comp (.snd A (.prod .nat .nat)) k) (.pair (.snd A .nat) (.snd A .nat)) := .sndPair _ _
    let body := RPred.and (pairRel R₁ R₂) (.pull (.snd A (.prod .nat .nat)) (.eq .nat))
    let dK : RelProof paTheory (.and R₁ R₂) (.pull k body) :=
      .trans
        (.andIntro
          (.trans
            (.andIntro
              (.trans (.andElimL _ _) (.trans (.pullIdR R₁) (.trans (.pullMorEq hR1.symm R₁) (.pullCompR k _ R₁))))
              (.trans (.andElimR _ _) (.trans (.pullIdR R₂) (.trans (.pullMorEq hR2.symm R₂) (.pullCompR k _ R₂)))))
            (.pullAndL k _ _))
          (.trans (.topIntro _)
            (.trans (eqReflOf (.snd A .nat))
              (.trans (.pullMorEq hEq.symm (.eq .nat)) (.pullCompR k (.snd A (.prod .nat .nat)) (.eq .nat))))))
        (.pullAndL k _ _)
    exact .existsIntro
      (.trans dK
        (.trans (.pullMono k (.existsUnit body))
          (.trans (.pullCompL k (.fst A (.prod .nat .nat)) (.existsFst body))
            (.pullMorEq (.fstPair _ _) (.existsFst body)))))

/-- Prove `top ≤ translateForm (.eq t₁ t₂)` whenever `translateTerm t₁ ≤ translateTerm t₂`! -/
def eqFormOfTermLe {n : ℕ} {t₁ t₂ : PATerm n}
    (h : RelProof paTheory (translateTerm t₁) (translateTerm t₂)) :
    RelProof paTheory (.top (natVec n)) (translateForm (.eq t₁ t₂)) :=
  .trans (translateTermIsFun t₁).total
    (.trans (.existsMono (.andIntro (.refl _) h)) (eqFormIffExists t₁ t₂).mpr)

/-- **Main Proof-Theoretic Lower Bound (`interpretPA`):**
every derivation `d : PADeriv φ` in classical first-order Peano Arithmetic
(with arbitrary parameters in induction) compiles syntactically into a valid
derivation `RelProof paTheory (.top (natVec n)) (translateForm φ)` inside our
first-class relational Horn calculus! -/
def interpretPA : {n : ℕ} → {φ : PAForm n} → PADeriv φ →
    RelProof paTheory (.top (natVec n)) (translateForm φ)
  | _, _, .axK φ ψ =>
    let P := translateForm φ
    let Q := translateForm ψ
    .implIntro (.implIntro (.trans (.andElimL _ Q) (.andElimR _ P)))
  | _, _, .axS φ ψ χ =>
    let P := translateForm φ
    let Q := translateForm ψ
    let R := translateForm χ
    let ctx := RPred.and (.and (.and (.top _) (.impl P (.impl Q R))) (.impl P Q)) P
    let hP : RelProof paTheory ctx P := .andElimR _ P
    let hPQ : RelProof paTheory ctx (.impl P Q) := .trans (.andElimL _ P) (.andElimR _ _)
    let hPQR : RelProof paTheory ctx (.impl P (.impl Q R)) :=
      .trans (.andElimL _ P) (.trans (.andElimL _ _) (.andElimR _ _))
    let hQ : RelProof paTheory ctx Q := .trans (.andIntro hPQ hP) (.mp P Q)
    let hQR : RelProof paTheory ctx (.impl Q R) := .trans (.andIntro hPQR hP) (.mp P (.impl Q R))
    .implIntro (.implIntro (.implIntro (.trans (.andIntro hQR hQ) (.mp Q R))))
  | _, _, .axDNE φ =>
    .implIntro (.trans (.andElimR _ _) (.dne (translateForm φ)))
  | _, _, .mp d₁ d₂ =>
    .trans (.andIntro (interpretPA d₁) (interpretPA d₂)) (.mp _ _)
  | n, _, .allElim φ t =>
    let P := translateForm φ
    let R := translateTerm t
    let h1 : RelProof paTheory (.and (.top (natVec n)) (.forallFst P))
        (.existsFst (.and R (.pull (.fst (natVec n) .nat) (.forallFst P)))) :=
      .trans (.andIntro (.trans (.topIntro _) (translateTermIsFun t).total) (.andElimR _ _))
        (existsAndL R (.forallFst P)).mp
    .implIntro
      (.trans h1
        (.trans (.existsMono (.andMono (.refl R) (.forallCounit P)))
          (translateFormSubst0 t φ).mpr))
  | _, _, .allDist φ ψ =>
    let P := translateForm φ
    let Q := translateForm ψ
    .implIntro (.implIntro (.forallIntro
      (.trans
        (.andIntro
          (.trans (.pullMono _ (.trans (.andElimL _ _) (.andElimR _ _))) (.forallCounit (.impl P Q)))
          (.trans (.pullMono _ (.andElimR _ _)) (.forallCounit P)))
        (.mp P Q))))
  | n, _, .allWk φ =>
    .implIntro (.forallIntro (.trans (.pullMono (.fst (natVec n) .nat) (.andElimR _ _))
      (translateFormWk φ).mpr))
  | n, _, .gen d =>
    .forallIntro (.trans (.topIntro _) (interpretPA d))
  | _, _, .eqRefl t => eqFormOfTermLe (.refl _)
  | n, _, .eqSubst t₁ t₂ φ => by
    let A := natVec n
    let R₁ := translateTerm t₁
    let R₂ := translateTerm t₂
    let P := translateForm φ
    refine .implIntro (.implIntro ?_)
    -- Context has `∃ y, R₁(v, y) ∧ R₂(v, y)` and `∃ y', R₂(v, y') ∧ P(v, y')`.
    -- Pull out `y` then `y'`: by `R₂.funcAt`, `y = y'`; by `eqSubstOn`, `P(v, y)`; hence `∃ y, R₁(v, y) ∧ P(v, y)`!
    let d1 : RelProof paTheory
        (.and (.and (.top A) (translateForm (.eq t₁ t₂))) (translateForm (substForm0 t₂ φ)))
        (.and (.existsFst (.and R₁ R₂)) (.existsFst (.and R₂ P))) :=
      .andMono (.trans (.andElimR _ _) (eqFormIffExists t₁ t₂).mp)
        (translateFormSubst0 t₂ φ).mp
    let Y := RType.prod (.prod A .nat) .nat
    let aY : RMor Y A := .comp (.fst A .nat) (.fst (.prod A .nat) .nat)
    let y1 : RMor Y .nat := .comp (.snd A .nat) (.fst (.prod A .nat) .nat)
    let y2 : RMor Y .nat := .snd (.prod A .nat) .nat
    have h1 : MorEq (.fst (.prod A .nat) .nat) (.pair aY y1) :=
      .symm (.trans (.symm (.pairComp (.fst A .nat) (.snd A .nat) _))
        (.trans (.compCongr (.pairEta A .nat) (.refl _)) (.compIdL _)))
    have h2 : MorEq (.prodL (.fst A .nat)) (.pair aY y2) := .refl _
    let dEq : RelProof paTheory
        (.and (.pull (.fst (.prod A .nat) .nat) (.and R₁ R₂)) (.pull (.prodL (.fst A .nat)) (.and R₂ P)))
        (.pull (.pair y1 y2) (.eq .nat)) :=
      .trans
        (.andMono
          (.trans (.pullMono _ (.andElimR R₁ R₂)) (.pullMorEq h1 R₂))
          (.trans (.pullMono _ (.andElimL R₂ P)) (.pullMorEq h2 R₂)))
        ((translateTermIsFun t₂).funcAt aY y1 y2)
    let qP : RPred (.prod Y .nat) := .pull (.pair (.comp aY (.fst Y .nat)) (.snd Y .nat)) P
    have hq2 : MorEq (.comp (.pair (.comp aY (.fst Y .nat)) (.snd Y .nat)) (.pair (.id Y) y2)) (.pair aY y2) :=
      .trans (.pairComp _ _ _)
        (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR aY)))
          (.sndPair _ _))
    have hq1 : MorEq (.comp (.pair (.comp aY (.fst Y .nat)) (.snd Y .nat)) (.pair (.id Y) y1)) (.fst (.prod A .nat) .nat) :=
      .trans (.pairComp _ _ _)
        (.trans (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR aY)))
            (.sndPair _ _))
          (.trans (.symm (.pairComp _ _ _)) (.trans (.compCongr (.pairEta A .nat) (.refl _)) (.compIdL _))))
    let dP1 : RelProof paTheory
        (.and (.pull (.fst (.prod A .nat) .nat) (.and R₁ R₂)) (.pull (.prodL (.fst A .nat)) (.and R₂ P)))
        (.pull (.fst (.prod A .nat) .nat) (.and R₁ P)) :=
      .trans
        (.andIntro
          (.trans (.andElimL _ _) (.pullMono _ (.andElimL R₁ R₂)))
          (.trans
            (.andIntro dEq
              (.trans (.andElimR _ _)
                (.trans (.pullMono _ (.andElimR R₂ P))
                  (.trans (.pullMorEq (.trans h2 hq2.symm) P) (.pullCompR _ _ P)))))
            (.trans (eqSubstOn y1 y2 qP) (.trans (.pullCompL _ _ P) (.pullMorEq hq1 P)))))
        (.pullAndL (.fst (.prod A .nat) .nat) R₁ P)
    exact .trans d1
      (.trans (existsAndL _ _).mp
        (.trans (.existsMono
            (.trans (.andMono (.refl _) (.beckChevalleyExists (.fst A .nat) _))
              (.trans (existsAndR _ _).mp (.existsIntro dP1))))
          (translateFormSubst0 t₁ φ).mpr))
  | n, _, .paSuccNeZero t => by
    let A := natVec n
    refine .implIntro ?_
    refine .trans (.trans (.andElimR _ _) (eqFormIffExists (.succ t) .zero).mp) (.existsIntro ?_)
    -- Context `A × Nat`: `(∃ w, R_t(v, w) ∧ w + 1 = y) ∧ (0 = y) ⊢ bot`
    let step1 : RelProof paTheory (.and (.relComp (translateTerm t) (.graph .succ)) (.graph (.constNat A 0)))
        (.existsFst (.and (.and (.pull (.compLeft A .nat .nat) (translateTerm t))
            (.pull (.compRight A .nat .nat) (.graph .succ)))
          (.pull (.fst (.prod A .nat) .nat) (.graph (.constNat A 0))))) :=
      (existsAndL _ _).mp
    let Y := RType.prod (.prod A .nat) .nat
    let wY : RMor Y .nat := .snd (.prod A .nat) .nat
    let yY : RMor Y .nat := .comp (.snd A .nat) (.fst (.prod A .nat) .nat)
    let z0 : RMor Y .nat := .constNat Y 0
    have hSucc : MorEq (.comp (.prodL .succ) (.compRight A .nat .nat)) (.pair (.comp .succ wY) yY) :=
      .prodLPair _ _ .succ
    have hZero : MorEq (.comp (.prodL (.constNat A 0)) (.fst (.prod A .nat) .nat)) (.pair z0 yY) :=
      .trans (.pairComp _ _ _) (.pairCongr (.trans (.compAssoc _ _ _) (.constComp 0 _)) (.refl _))
    let dEq0 : RelProof paTheory
        (.and (.and (.pull (.compLeft A .nat .nat) (translateTerm t))
            (.pull (.compRight A .nat .nat) (.graph .succ)))
          (.pull (.fst (.prod A .nat) .nat) (.graph (.constNat A 0))))
        (.pull (.pair (.comp .succ wY) z0) (.eq .nat)) :=
      .trans
        (.andIntro
          (.trans (.andElimL _ _) (.trans (.andElimR _ _)
            (.trans (.pullCompL _ (.prodL .succ) (.eq .nat)) (.pullMorEq hSucc (.eq .nat)))))
          (.trans (.andElimR _ _)
            (.trans (.pullCompL _ (.prodL (.constNat A 0)) (.eq .nat))
              (.trans (.pullMorEq hZero (.eq .nat)) (eqSymmOn z0 yY)))))
        (eqTransOn (.comp .succ wY) yY z0)
    exact .trans step1
      (.existsIntro
        (.trans dEq0
          (.trans (eq0ToZero (.comp .succ wY))
            (.trans (.pullCompR wY .succ .zero)
              (.trans (.pullMono wY paAxSuccNeZero)
                (.trans (.pullBotL wY) (.botElim _)))))))
  | n, _, .paSuccInj t₁ t₂ => by
    let A := natVec n
    let R₁ := translateTerm t₁
    let R₂ := translateTerm t₂
    refine .implIntro ?_
    refine .trans (.trans (.andElimR _ _) (eqFormIffExists (.succ t₁) (.succ t₂)).mp)
      (.trans ?_ (eqFormIffExists t₁ t₂).mpr)
    -- Context `A × Nat`: `(∃ w₁, R₁(v, w₁) ∧ w₁ + 1 = y) ∧ (∃ w₂, R₂(v, w₂) ∧ w₂ + 1 = y)`
    -- Deduce `w₁ + 1 = w₂ + 1` → `w₁ = w₂` (by `paAxSuccInj`) → `R₁(v, w₁) ∧ R₂(v, w₁)` → `∃ w, R₁ ∧ R₂`!
    let b1 := RPred.and (.pull (.compLeft A .nat .nat) R₁) (.pull (.compRight A .nat .nat) (.graph .succ))
    let b2 := RPred.and (.pull (.compLeft A .nat .nat) R₂) (.pull (.compRight A .nat .nat) (.graph .succ))
    let Z := RType.prod (.prod (.prod A .nat) .nat) .nat
    let aZ : RMor Z A := .comp (.fst A .nat) (.comp (.fst (.prod A .nat) .nat) (.fst (.prod (.prod A .nat) .nat) .nat))
    let yZ : RMor Z .nat := .comp (.snd A .nat) (.comp (.fst (.prod A .nat) .nat) (.fst (.prod (.prod A .nat) .nat) .nat))
    let w1 : RMor Z .nat := .comp (.snd (.prod A .nat) .nat) (.fst (.prod (.prod A .nat) .nat) .nat)
    let w2 : RMor Z .nat := .snd (.prod (.prod A .nat) .nat) .nat
    have hR1 : MorEq (.comp (.compLeft A .nat .nat) (.fst (.prod (.prod A .nat) .nat) .nat)) (.pair aZ w1) :=
      .trans (.pairComp _ _ _) (.pairCongr (.compAssoc _ _ _) (.refl _))
    have hS1 : MorEq (.comp (.prodL .succ) (.comp (.compRight A .nat .nat) (.fst (.prod (.prod A .nat) .nat) .nat)))
        (.pair (.comp .succ w1) yZ) :=
      .trans (.compCongr (.refl _) (.trans (.pairComp _ _ _) (.pairCongr (.refl _) (.compAssoc _ _ _))))
        (.prodLPair _ _ .succ)
    have hR2 : MorEq (.comp (.compLeft A .nat .nat) (.prodL (.fst (.prod A .nat) .nat))) (.pair aZ w2) :=
      .trans (.pairComp _ _ _)
        (.pairCongr (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.fstProdL _)))
          (.sndProdL _))
    have hS2 : MorEq (.comp (.prodL .succ) (.comp (.compRight A .nat .nat) (.prodL (.fst (.prod A .nat) .nat))))
        (.pair (.comp .succ w2) yZ) :=
      .trans (.compCongr (.refl _) (.trans (.pairComp _ _ _)
          (.pairCongr (.sndProdL _)
            (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.fstProdL _))))))
        (.prodLPair _ _ .succ)
    have hInj : MorEq (.comp (.pair (.comp .succ (.fst .nat .nat)) (.comp .succ (.snd .nat .nat))) (.pair w1 w2))
        (.pair (.comp .succ w1) (.comp .succ w2)) :=
      .trans (.pairComp _ _ _)
        (.pairCongr (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.fstPair _ _)))
          (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.sndPair _ _))))
    let P1 := RPred.pull (.fst (.prod (.prod A .nat) .nat) .nat) b1
    let P2 := RPred.pull (.prodL (.fst (.prod A .nat) .nat)) b2
    let dW12 : RelProof paTheory (.and P1 P2) (.pull (.pair w1 w2) (.eq .nat)) :=
      .trans
        (.andIntro
          (.trans (.andElimL _ _) (.trans (.pullMono _ (.andElimR _ _))
            (.trans (.pullCompL _ _ _) (.trans (.pullCompL _ (.prodL .succ) (.eq .nat)) (.pullMorEq hS1 (.eq .nat))))))
          (.trans (.andElimR _ _) (.trans (.pullMono _ (.andElimR _ _))
            (.trans (.pullCompL _ _ _) (.trans (.pullCompL _ (.prodL .succ) (.eq .nat))
              (.trans (.pullMorEq hS2 (.eq .nat)) (eqSymmOn (.comp .succ w2) yZ)))))))
        (.trans (eqTransOn (.comp .succ w1) yZ (.comp .succ w2))
          (.trans (.pullMorEq hInj.symm (.eq .nat))
            (.trans (.pullCompR (.pair w1 w2) _ (.eq .nat)) (.pullMono (.pair w1 w2) paAxSuccInj))))
    let dR1 : RelProof paTheory (.and P1 P2) (.pull (.pair aZ w1) R₁) :=
      .trans (.andElimL _ _) (.trans (.pullMono _ (.andElimL _ _)) (.trans (.pullCompL _ _ R₁) (.pullMorEq hR1 R₁)))
    let qR2 : RPred (.prod Z .nat) := .pull (.pair (.comp aZ (.fst Z .nat)) (.snd Z .nat)) R₂
    have hq2 : MorEq (.comp (.pair (.comp aZ (.fst Z .nat)) (.snd Z .nat)) (.pair (.id Z) w2)) (.pair aZ w2) :=
      .trans (.pairComp _ _ _)
        (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR aZ))) (.sndPair _ _))
    have hq1 : MorEq (.comp (.pair (.comp aZ (.fst Z .nat)) (.snd Z .nat)) (.pair (.id Z) w1)) (.pair aZ w1) :=
      .trans (.pairComp _ _ _)
        (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR aZ))) (.sndPair _ _))
    let dR2 : RelProof paTheory (.and P1 P2) (.pull (.pair aZ w1) R₂) :=
      .trans
        (.andIntro dW12
          (.trans (.andElimR _ _) (.trans (.pullMono _ (.andElimL _ _))
            (.trans (.pullCompL _ _ R₂) (.trans (.pullMorEq (.trans hR2 hq2.symm) R₂) (.pullCompR _ _ R₂))))))
        (.trans (eqSubstOn w1 w2 qR2) (.trans (.pullCompL _ _ R₂) (.pullMorEq hq1 R₂)))
    have hBack : MorEq (.comp (.fst A .nat) (.pair aZ w1))
        (.comp (.fst A .nat) (.comp (.fst (.prod A .nat) .nat) (.fst (.prod (.prod A .nat) .nat) .nat))) :=
      .fstPair aZ w1
    let dEnd : RelProof paTheory (.and P1 P2)
        (.pull (.fst (.prod (.prod A .nat) .nat) .nat) (.pull (.fst (.prod A .nat) .nat)
          (.pull (.fst A .nat) (.existsFst (.and R₁ R₂))))) :=
      .trans (.trans (.andIntro dR1 dR2) (.pullAndL (.pair aZ w1) R₁ R₂))
        (.trans (.pullMono (.pair aZ w1) (.existsUnit (.and R₁ R₂)))
          (.trans (.pullCompL (.pair aZ w1) (.fst A .nat) _)
            (.trans (.pullMorEq hBack _)
              (.trans (.pullCompR _ (.fst A .nat) _)
                (.pullCompR (.fst (.prod (.prod A .nat) .nat) .nat) (.fst (.prod A .nat) .nat) _)))))
    exact .existsIntro
      (.trans (existsAndL _ _).mp
        (.existsIntro
          (.trans (.andMono (.refl _) (.beckChevalleyExists (.fst (.prod A .nat) .nat) b2))
            (.trans (existsAndR _ _).mp (.existsIntro dEnd)))))
  | n, _, .paAddZero t => by
    refine eqFormOfTermLe ?_
    -- `relComp (pairRel R_t (graph 0)) addRel ≤ R_t`
    let A := natVec n
    let R := translateTerm t
    let Y := RType.prod (.prod A .nat) (.prod .nat .nat)
    let aY : RMor Y A := .comp (.fst A .nat) (.fst (.prod A .nat) (.prod .nat .nat))
    let zY : RMor Y .nat := .comp (.snd A .nat) (.fst (.prod A .nat) (.prod .nat .nat))
    let xY : RMor Y .nat := .comp (.fst .nat .nat) (.snd (.prod A .nat) (.prod .nat .nat))
    let yY : RMor Y .nat := .comp (.snd .nat .nat) (.snd (.prod A .nat) (.prod .nat .nat))
    let z0 : RMor Y .nat := .constNat Y 0
    have hR : MorEq (.comp (.pair (.fst A (.prod .nat .nat)) (.comp (.fst .nat .nat) (.snd A (.prod .nat .nat))))
        (.compLeft A (.prod .nat .nat) .nat)) (.pair aY xY) :=
      .trans (.pairComp _ _ _) (.pairCongr (.fstPair _ _) (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.sndPair _ _))))
    have h0 : MorEq (.comp (.prodL (.constNat A 0))
        (.comp (.pair (.fst A (.prod .nat .nat)) (.comp (.snd .nat .nat) (.snd A (.prod .nat .nat))))
          (.compLeft A (.prod .nat .nat) .nat))) (.pair z0 yY) :=
      .trans (.compCongr (.refl _) (.trans (.pairComp _ _ _)
          (.pairCongr (.fstPair _ _) (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.sndPair _ _))))))
        (.trans (.prodLPair _ _ (.constNat A 0)) (.pairCongr (.constComp 0 _) (.refl _)))
    let qAdd : RPred (.prod Y .nat) :=
      .pull (.pair (.pair (.comp xY (.fst Y .nat)) (.snd Y .nat)) (.comp zY (.fst Y .nat))) addRel
    have hqY : MorEq (.comp (.pair (.pair (.comp xY (.fst Y .nat)) (.snd Y .nat)) (.comp zY (.fst Y .nat)))
        (.pair (.id Y) yY)) (.compRight A (.prod .nat .nat) .nat) :=
      .trans (.pairComp _ _ _)
        (.pairCongr
          (.trans (.pairComp _ _ _)
            (.trans (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR xY)))
                (.sndPair _ _))
              (.trans (.symm (.pairComp _ _ _)) (.trans (.compCongr (.pairEta .nat .nat) (.refl _)) (.compIdL _)))))
          (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR zY))))
    have hq0 : MorEq (.comp (.pair (.pair (.comp xY (.fst Y .nat)) (.snd Y .nat)) (.comp zY (.fst Y .nat)))
        (.pair (.id Y) z0)) (.comp paZeroCase (.pair xY zY)) :=
      .trans (.pairComp _ _ _)
        (.trans (.pairCongr
            (.trans (.pairComp _ _ _)
              (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR xY)))
                (.sndPair _ _)))
            (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR zY))))
          (.symm (.trans (.pairComp _ _ _)
            (.pairCongr (.trans (.pairComp _ _ _) (.pairCongr (.fstPair _ _) (.constComp 0 _))) (.sndPair _ _)))))
    let body := RPred.and (.pull (.compLeft A (.prod .nat .nat) .nat) (pairRel R (.graph (.constNat A 0))))
      (.pull (.compRight A (.prod .nat .nat) .nat) addRel)
    let dEqXZ : RelProof paTheory body (.pull (.pair zY xY) (.eq .nat)) :=
      .trans
        (.andIntro
          (.trans (.andElimL _ _) (.trans (.pullMono _ (.andElimR _ _))
            (.trans (.pullCompL _ _ _) (.trans (.pullCompL _ (.prodL (.constNat A 0)) (.eq .nat)) (.pullMorEq h0 (.eq .nat))))))
          (.trans (.andElimR _ _) (.trans (.pullMorEq hqY.symm addRel) (.pullCompR _ _ addRel))))
        (.trans (eqSubstOn z0 yY qAdd)
          (.trans (.pullCompL _ _ addRel)
            (.trans (.pullMorEq hq0 addRel)
              (.trans (.pullCompR (.pair xY zY) paZeroCase addRel)
                (.trans (.pullMono (.pair xY zY) paAxAddZeroL) (eqSymmOn xY zY))))))
    let qR : RPred (.prod Y .nat) := .pull (.pair (.comp aY (.fst Y .nat)) (.snd Y .nat)) R
    have hrX : MorEq (.comp (.pair (.comp aY (.fst Y .nat)) (.snd Y .nat)) (.pair (.id Y) xY)) (.pair aY xY) :=
      .trans (.pairComp _ _ _)
        (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR aY))) (.sndPair _ _))
    have hrZ : MorEq (.comp (.pair (.comp aY (.fst Y .nat)) (.snd Y .nat)) (.pair (.id Y) zY))
        (.fst (.prod A .nat) (.prod .nat .nat)) :=
      .trans (.pairComp _ _ _)
        (.trans (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR aY))) (.sndPair _ _))
          (.trans (.symm (.pairComp _ _ _)) (.trans (.compCongr (.pairEta A .nat) (.refl _)) (.compIdL _))))
    exact .existsIntro
      (.trans
        (.andIntro dEqXZ
          (.trans (.andElimL _ _) (.trans (.pullMono _ (.andElimL _ _))
            (.trans (.pullCompL _ _ R) (.trans (.pullMorEq (.trans hR hrX.symm) R) (.pullCompR _ _ R))))))
        (.trans (eqSubstOn zY xY qR) (.trans (.pullCompL _ _ R) (.pullMorEq hrZ R))))
  | n, _, .paAddSucc t₁ t₂ => by
    refine eqFormOfTermLe ?_
    -- `relComp (pairRel R₁ (relComp R₂ (graph succ))) addRel ≤ relComp (relComp (pairRel R₁ R₂) addRel) (graph succ)`
    let A := natVec n
    let R₁ := translateTerm t₁
    let R₂ := translateTerm t₂
    -- Factor through `relComp (pairRel R₁ R₂) (pull paSuccCase addRel)`!
    -- Wait: simpler to unpack `∃ (x, y'). R₁(a, x) ∧ (∃ y, R₂(a, y) ∧ y + 1 = y') ∧ addRel((x, y'), z)` directly!
    let P := RPred.and (.pull (.compLeft A (.prod .nat .nat) .nat) (pairRel R₁ (.relComp R₂ (.graph .succ))))
      (.pull (.compRight A (.prod .nat .nat) .nat) addRel)
    let innerS := RPred.and (.pull (.compLeft A .nat .nat) R₂) (.pull (.compRight A .nat .nat) (.graph .succ))
    let m2 : RMor (.prod (.prod A .nat) (.prod .nat .nat)) (.prod A .nat) :=
      .comp (.pair (.fst A (.prod .nat .nat)) (.comp (.snd .nat .nat) (.snd A (.prod .nat .nat))))
        (.compLeft A (.prod .nat .nat) .nat)
    let hUnpack : RelProof paTheory P
        (.existsFst (.and (.pull (.fst _ .nat) P) (.pull (.prodL m2) innerS))) :=
      .trans
        (.andIntro (.refl P)
          (.trans (.andElimL _ _) (.trans (.pullMono _ (.andElimR _ _))
            (.trans (.pullCompL _ _ (.existsFst innerS)) (.beckChevalleyExists m2 innerS)))))
        (existsAndR P _).mp
    let Y := RType.prod (.prod (.prod A .nat) (.prod .nat .nat)) .nat
    let aY : RMor Y A := .comp (.fst A .nat) (.comp (.fst (.prod A .nat) (.prod .nat .nat)) (.fst _ .nat))
    let zY : RMor Y .nat := .comp (.snd A .nat) (.comp (.fst (.prod A .nat) (.prod .nat .nat)) (.fst _ .nat))
    let xY : RMor Y .nat := .comp (.fst .nat .nat) (.comp (.snd (.prod A .nat) (.prod .nat .nat)) (.fst _ .nat))
    let y'Y : RMor Y .nat := .comp (.snd .nat .nat) (.comp (.snd (.prod A .nat) (.prod .nat .nat)) (.fst _ .nat))
    let yY : RMor Y .nat := .snd _ .nat
    have hR1 : MorEq (.comp (.pair (.fst A (.prod .nat .nat)) (.comp (.fst .nat .nat) (.snd A (.prod .nat .nat))))
        (.comp (.compLeft A (.prod .nat .nat) .nat) (.fst _ .nat))) (.pair aY xY) :=
      .trans (.compCongr (.refl _) (.trans (.pairComp _ _ _) (.pairCongr (.compAssoc _ _ _) (.refl _))))
        (.trans (.pairComp _ _ _) (.pairCongr (.fstPair _ _) (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.sndPair _ _)))))
    have hR2 : MorEq (.comp (.compLeft A .nat .nat) (.prodL m2)) (.pair aY yY) := by
      have hm2 : MorEq (.comp m2 (.fst _ .nat)) (.pair aY y'Y) :=
        .trans (.compAssoc _ _ _)
          (.trans (.compCongr (.refl _) (.trans (.pairComp _ _ _) (.pairCongr (.compAssoc _ _ _) (.refl _))))
            (.trans (.pairComp _ _ _) (.pairCongr (.fstPair _ _) (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.sndPair _ _))))))
      exact .trans (.pairComp _ _ _)
        (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstProdL m2))
          (.trans (.compCongr (.refl _) hm2) (.fstPair _ _)))) (.sndProdL m2))
    have hEqS : MorEq (.comp (.prodL .succ) (.comp (.compRight A .nat .nat) (.prodL m2)))
        (.pair (.comp .succ yY) y'Y) := by
      have hm2 : MorEq (.comp m2 (.fst _ .nat)) (.pair aY y'Y) :=
        .trans (.compAssoc _ _ _)
          (.trans (.compCongr (.refl _) (.trans (.pairComp _ _ _) (.pairCongr (.compAssoc _ _ _) (.refl _))))
            (.trans (.pairComp _ _ _) (.pairCongr (.fstPair _ _) (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.sndPair _ _))))))
      exact .trans (.compCongr (.refl _) (.trans (.pairComp _ _ _)
          (.pairCongr (.sndProdL m2) (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstProdL m2))
            (.trans (.compCongr (.refl _) hm2) (.sndPair _ _)))))))
        (.prodLPair _ _ .succ)
    let qAdd : RPred (.prod Y .nat) :=
      .pull (.pair (.pair (.comp xY (.fst Y .nat)) (.snd Y .nat)) (.comp zY (.fst Y .nat))) addRel
    have hqY' : MorEq (.comp (.pair (.pair (.comp xY (.fst Y .nat)) (.snd Y .nat)) (.comp zY (.fst Y .nat)))
        (.pair (.id Y) y'Y)) (.comp (.compRight A (.prod .nat .nat) .nat) (.fst _ .nat)) :=
      .trans
        (.trans (.pairComp _ _ _)
          (.pairCongr
            (.trans (.pairComp _ _ _)
              (.trans (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR xY))) (.sndPair _ _))
                (.trans (.symm (.pairComp _ _ _)) (.trans (.compCongr (.pairEta .nat .nat) (.refl _)) (.compIdL _)))))
            (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR zY)))))
        (.symm (.trans (.pairComp _ _ _) (.pairCongr (.refl _) (.compAssoc _ _ _))))
    have hqS : MorEq (.comp (.pair (.pair (.comp xY (.fst Y .nat)) (.snd Y .nat)) (.comp zY (.fst Y .nat)))
        (.pair (.id Y) (.comp .succ yY))) (.comp paSuccCase (.pair (.pair xY yY) zY)) :=
      .trans (.pairComp _ _ _)
        (.trans (.pairCongr
            (.trans (.pairComp _ _ _)
              (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR xY))) (.sndPair _ _)))
            (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR zY))))
          (.symm (.trans (.pairComp _ _ _)
            (.pairCongr (.trans (.pairComp _ _ _)
                (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.fstPair _ _)))
                  (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.trans (.compAssoc _ _ _)
                    (.trans (.compCongr (.refl _) (.fstPair _ _)) (.sndPair _ _)))))))
              (.sndPair _ _)))))
    let dAddSucc : RelProof paTheory (.and (.pull (.fst _ .nat) P) (.pull (.prodL m2) innerS))
        (.pull (.pair (.pair xY yY) zY) addSuccRHS) :=
      .trans
        (.andIntro
          (.trans (.andElimR _ _) (.trans (.pullMono _ (.andElimR _ _))
            (.trans (.pullCompL _ _ _) (.trans (.pullCompL _ (.prodL .succ) (.eq .nat)) (.pullMorEq hEqS (.eq .nat))))))
          (.trans (.andElimL _ _) (.trans (.pullMono _ (.andElimR _ _))
            (.trans (.pullCompL _ _ addRel) (.trans (.pullMorEq hqY'.symm addRel) (.pullCompR _ _ addRel))))))
        (.trans (eqSubstOn (.comp .succ yY) y'Y qAdd)
          (.trans (.pullCompL _ _ addRel)
            (.trans (.pullMorEq hqS addRel)
              (.trans (.pullCompR (.pair (.pair xY yY) zY) paSuccCase addRel)
                (.pullMono (.pair (.pair xY yY) zY) paAxAddSuccL)))))
    -- Unpack `w` from `addSuccRHS`: `addRel((xY, yY), w) ∧ w + 1 = zY` → construct RHS!
    let addBody := RPred.and (.pull (.compLeft (.prod .nat .nat) .nat .nat) addRel)
      (.pull (.compRight (.prod .nat .nat) .nat .nat) (.graph .succ))
    let dPack2 : RelProof paTheory (.and (.pull (.fst _ .nat) P) (.pull (.prodL m2) innerS))
        (.existsFst (.and (.pull (.fst Y .nat) (.and (.pull (.fst _ .nat) P) (.pull (.prodL m2) innerS)))
          (.pull (.prodL (.pair (.pair xY yY) zY)) addBody))) :=
      .trans (.andIntro (.refl _) (.trans dAddSucc (.beckChevalleyExists (.pair (.pair xY yY) zY) addBody)))
        (existsAndR _ _).mp
    let W := RType.prod Y .nat
    let aW : RMor W A := .comp aY (.fst Y .nat)
    let zW : RMor W .nat := .comp zY (.fst Y .nat)
    let xW : RMor W .nat := .comp xY (.fst Y .nat)
    let yW : RMor W .nat := .comp yY (.fst Y .nat)
    let wW : RMor W .nat := .snd Y .nat
    let mTarget1 : RMor W (.prod (.prod A .nat) (.prod .nat .nat)) := .pair (.pair aW wW) (.pair xW yW)
    let mTarget2 : RMor W (.prod (.prod A .nat) .nat) := .pair (.pair aW zW) wW
    have ht1 : MorEq (.comp (.pair (.fst A (.prod .nat .nat)) (.comp (.fst .nat .nat) (.snd A (.prod .nat .nat))))
        (.comp (.compLeft A (.prod .nat .nat) .nat) mTarget1)) (.pair aW xW) :=
      .trans (.compCongr (.refl _) (.trans (.pairComp _ _ _)
          (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.fstPair _ _))) (.sndPair _ _))))
        (.trans (.pairComp _ _ _) (.pairCongr (.fstPair _ _) (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.sndPair _ _)) (.fstPair _ _)))))
    have ht2 : MorEq (.comp (.pair (.fst A (.prod .nat .nat)) (.comp (.snd .nat .nat) (.snd A (.prod .nat .nat))))
        (.comp (.compLeft A (.prod .nat .nat) .nat) mTarget1)) (.pair aW yW) :=
      .trans (.compCongr (.refl _) (.trans (.pairComp _ _ _)
          (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.fstPair _ _))) (.sndPair _ _))))
        (.trans (.pairComp _ _ _) (.pairCongr (.fstPair _ _) (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.sndPair _ _)) (.sndPair _ _)))))
    have htAdd : MorEq (.comp (.compRight A (.prod .nat .nat) .nat) mTarget1)
        (.comp (.compLeft (.prod .nat .nat) .nat .nat) (.prodL (.pair (.pair xY yY) zY))) :=
      .trans
        (.trans (.pairComp _ _ _)
          (.pairCongr (.sndPair _ _) (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.sndPair _ _)))))
        (.symm (.trans (.pairComp _ _ _)
          (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstProdL _))
            (.trans (.symm (.compAssoc _ _ _)) (.trans (.compCongr (.fstPair _ _) (.refl _)) (.pairComp _ _ _))))) (.sndProdL _))))
    have htSucc : MorEq (.comp (.compRight A .nat .nat) mTarget2)
        (.comp (.compRight (.prod .nat .nat) .nat .nat) (.prodL (.pair (.pair xY yY) zY))) :=
      .trans
        (.trans (.pairComp _ _ _)
          (.pairCongr (.sndPair _ _) (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.sndPair _ _)))))
        (.symm (.trans (.pairComp _ _ _)
          (.pairCongr (.sndProdL _) (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstProdL _))
            (.trans (.symm (.compAssoc _ _ _)) (.compCongr (.sndPair _ _) (.refl _))))))))
    have hCompL2 : MorEq (.comp (.fst (.prod A .nat) (.prod .nat .nat)) mTarget1) (.comp (.compLeft A .nat .nat) mTarget2) :=
      .trans (.fstPair _ _)
        (.symm (.trans (.pairComp _ _ _)
          (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.fstPair _ _))) (.sndPair _ _))))
    have hFstFinal : MorEq (.comp (.fst (.prod A .nat) .nat) mTarget2)
        (.comp (.fst (.prod A .nat) (.prod .nat .nat)) (.comp (.fst _ .nat) (.fst Y .nat))) :=
      .trans (.fstPair _ _)
        (.trans (.pairCongr (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.compAssoc _ _ _)))
            (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.compAssoc _ _ _))))
          (.trans (.symm (.pairComp (.fst A .nat) (.snd A .nat) _))
            (.trans (.compCongr (.pairEta A .nat) (.refl _)) (.compIdL _))))
    let innerAdd := RPred.and (.pull (.compLeft A (.prod .nat .nat) .nat) (pairRel R₁ R₂))
      (.pull (.compRight A (.prod .nat .nat) .nat) addRel)
    let outerBody := RPred.and (.pull (.compLeft A .nat .nat) (.existsFst innerAdd))
      (.pull (.compRight A .nat .nat) (.graph .succ))
    let srcW : RPred W :=
      .and (.pull (.fst Y .nat) (.and (.pull (.fst _ .nat) P) (.pull (.prodL m2) innerS)))
           (.pull (.prodL (.pair (.pair xY yY) zY)) addBody)
    let dR1W : RelProof paTheory srcW (.pull (.pair aW xW) R₁) :=
      .trans (.andElimL _ _) (.trans (.pullMono _ (.trans (.andElimL _ _) (.trans (.pullMono _ (.trans (.andElimL _ _) (.pullMono _ (.andElimL _ _))))
        (.trans (.pullCompL _ _ _) (.trans (.pullCompL _ _ R₁) (.pullMorEq hR1 R₁))))))
        (.trans (.pullCompL _ _ R₁) (.pullMorEq (.pairComp _ _ _) R₁)))
    let dR2W : RelProof paTheory srcW (.pull (.pair aW yW) R₂) :=
      .trans (.andElimL _ _) (.trans (.pullMono _ (.trans (.andElimR _ _) (.trans (.pullMono _ (.andElimL _ _))
        (.trans (.pullCompL _ _ R₂) (.pullMorEq hR2 R₂)))))
        (.trans (.pullCompL _ _ R₂) (.pullMorEq (.pairComp _ _ _) R₂)))
    let dAddW : RelProof paTheory srcW (.pull mTarget1 innerAdd) :=
      .trans
        (.andIntro
          (.trans (.andIntro (.trans dR1W (.trans (.pullMorEq ht1.symm R₁) (.pullCompR _ _ R₁)))
              (.trans dR2W (.trans (.pullMorEq ht2.symm R₂) (.pullCompR _ _ R₂))))
            (.trans (.pullAndL _ _ _) (.pullCompR mTarget1 _ (pairRel R₁ R₂))))
          (.trans (.andElimR _ _) (.trans (.pullMono _ (.andElimL _ _))
            (.trans (.pullCompL _ _ addRel) (.trans (.pullMorEq htAdd.symm addRel) (.pullCompR mTarget1 _ addRel))))))
        (.pullAndL mTarget1 _ _)
    let dOuter : RelProof paTheory srcW
        (.pull (.fst Y .nat) (.pull (.fst _ .nat) (.pull (.fst (.prod A .nat) (.prod .nat .nat)) (.existsFst outerBody)))) :=
      .trans
        (.andIntro
          (.trans dAddW (.trans (.pullMono mTarget1 (.existsUnit innerAdd))
            (.trans (.pullCompL mTarget1 _ _) (.trans (.pullMorEq hCompL2 _) (.pullCompR mTarget2 _ _)))))
          (.trans (.andElimR _ _) (.trans (.pullMono _ (.andElimR _ _))
            (.trans (.pullCompL _ _ (.graph .succ))
              (.trans (.pullMorEq htSucc.symm (.graph .succ)) (.pullCompR mTarget2 _ (.graph .succ)))))))
        (.trans (.pullAndL mTarget2 _ _)
          (.trans (.pullMono mTarget2 (.existsUnit outerBody))
            (.trans (.pullCompL mTarget2 _ _)
              (.trans (.pullMorEq hFstFinal _)
                (.trans (.pullCompR _ (.fst (.prod A .nat) (.prod .nat .nat)) _)
                  (.pullCompR (.fst Y .nat) (.fst _ .nat) _))))))
    exact .existsIntro (.trans hUnpack (.existsIntro (.trans dPack2 (.existsIntro dOuter))))
  | n, _, .paMulZero t => by
    refine eqFormOfTermLe ?_
    let A := natVec n
    let R := translateTerm t
    let Y := RType.prod (.prod A .nat) (.prod .nat .nat)
    let zY : RMor Y .nat := .comp (.snd A .nat) (.fst (.prod A .nat) (.prod .nat .nat))
    let xY : RMor Y .nat := .comp (.fst .nat .nat) (.snd (.prod A .nat) (.prod .nat .nat))
    let yY : RMor Y .nat := .comp (.snd .nat .nat) (.snd (.prod A .nat) (.prod .nat .nat))
    let z0 : RMor Y .nat := .constNat Y 0
    have h0 : MorEq (.comp (.prodL (.constNat A 0))
        (.comp (.pair (.fst A (.prod .nat .nat)) (.comp (.snd .nat .nat) (.snd A (.prod .nat .nat))))
          (.compLeft A (.prod .nat .nat) .nat))) (.pair z0 yY) :=
      .trans (.compCongr (.refl _) (.trans (.pairComp _ _ _)
          (.pairCongr (.fstPair _ _) (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.sndPair _ _))))))
        (.trans (.prodLPair _ _ (.constNat A 0)) (.pairCongr (.constComp 0 _) (.refl _)))
    let qMul : RPred (.prod Y .nat) :=
      .pull (.pair (.pair (.comp xY (.fst Y .nat)) (.snd Y .nat)) (.comp zY (.fst Y .nat))) mulRel
    have hqY : MorEq (.comp (.pair (.pair (.comp xY (.fst Y .nat)) (.snd Y .nat)) (.comp zY (.fst Y .nat)))
        (.pair (.id Y) yY)) (.compRight A (.prod .nat .nat) .nat) :=
      .trans (.pairComp _ _ _)
        (.pairCongr
          (.trans (.pairComp _ _ _)
            (.trans (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR xY))) (.sndPair _ _))
              (.trans (.symm (.pairComp _ _ _)) (.trans (.compCongr (.pairEta .nat .nat) (.refl _)) (.compIdL _)))))
          (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR zY))))
    have hq0 : MorEq (.comp (.pair (.pair (.comp xY (.fst Y .nat)) (.snd Y .nat)) (.comp zY (.fst Y .nat)))
        (.pair (.id Y) z0)) (.comp paZeroCase (.pair xY zY)) :=
      .trans (.pairComp _ _ _)
        (.trans (.pairCongr
            (.trans (.pairComp _ _ _)
              (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR xY))) (.sndPair _ _)))
            (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR zY))))
          (.symm (.trans (.pairComp _ _ _)
            (.pairCongr (.trans (.pairComp _ _ _) (.pairCongr (.fstPair _ _) (.constComp 0 _))) (.sndPair _ _)))))
    have hOut : MorEq (.comp (.prodL (.constNat A 0)) (.fst (.prod A .nat) (.prod .nat .nat))) (.pair z0 zY) :=
      .trans (.pairComp _ _ _) (.pairCongr (.trans (.compAssoc _ _ _) (.constComp 0 _)) (.refl _))
    exact .existsIntro
      (.trans
        (.andIntro
          (.trans (.andElimL _ _) (.trans (.pullMono _ (.andElimR _ _))
            (.trans (.pullCompL _ _ _) (.trans (.pullCompL _ (.prodL (.constNat A 0)) (.eq .nat)) (.pullMorEq h0 (.eq .nat))))))
          (.trans (.andElimR _ _) (.trans (.pullMorEq hqY.symm mulRel) (.pullCompR _ _ mulRel))))
        (.trans (eqSubstOn z0 yY qMul)
          (.trans (.pullCompL _ _ mulRel)
            (.trans (.pullMorEq hq0 mulRel)
              (.trans (.pullCompR (.pair xY zY) paZeroCase mulRel)
                (.trans (.pullMono (.pair xY zY) paAxMulZeroL)
                  (.trans (.pullCompL (.pair xY zY) (.snd .nat .nat) .zero)
                    (.trans (.pullMorEq (.sndPair xY zY) .zero)
                      (.trans (zeroToEq0 zY)
                        (.trans (eqSymmOn zY z0)
                          (.trans (.pullMorEq hOut.symm (.eq .nat))
                            (.pullCompR (.fst (.prod A .nat) (.prod .nat .nat)) _ (.eq .nat)))))))))))))
  | n, _, .paMulSucc t₁ t₂ => by
    refine eqFormOfTermLe ?_
    -- `relComp (pairRel R₁ (relComp R₂ (graph succ))) mulRel ≤ relComp (pairRel (relComp (pairRel R₁ R₂) mulRel) R₁) addRel`
    let A := natVec n
    let R₁ := translateTerm t₁
    let R₂ := translateTerm t₂
    let P := RPred.and (.pull (.compLeft A (.prod .nat .nat) .nat) (pairRel R₁ (.relComp R₂ (.graph .succ))))
      (.pull (.compRight A (.prod .nat .nat) .nat) mulRel)
    let innerS := RPred.and (.pull (.compLeft A .nat .nat) R₂) (.pull (.compRight A .nat .nat) (.graph .succ))
    let m2 : RMor (.prod (.prod A .nat) (.prod .nat .nat)) (.prod A .nat) :=
      .comp (.pair (.fst A (.prod .nat .nat)) (.comp (.snd .nat .nat) (.snd A (.prod .nat .nat))))
        (.compLeft A (.prod .nat .nat) .nat)
    let hUnpack : RelProof paTheory P
        (.existsFst (.and (.pull (.fst _ .nat) P) (.pull (.prodL m2) innerS))) :=
      .trans
        (.andIntro (.refl P)
          (.trans (.andElimL _ _) (.trans (.pullMono _ (.andElimR _ _))
            (.trans (.pullCompL _ _ (.existsFst innerS)) (.beckChevalleyExists m2 innerS)))))
        (existsAndR P _).mp
    let Y := RType.prod (.prod (.prod A .nat) (.prod .nat .nat)) .nat
    let aY : RMor Y A := .comp (.fst A .nat) (.comp (.fst (.prod A .nat) (.prod .nat .nat)) (.fst _ .nat))
    let zY : RMor Y .nat := .comp (.snd A .nat) (.comp (.fst (.prod A .nat) (.prod .nat .nat)) (.fst _ .nat))
    let xY : RMor Y .nat := .comp (.fst .nat .nat) (.comp (.snd (.prod A .nat) (.prod .nat .nat)) (.fst _ .nat))
    let y'Y : RMor Y .nat := .comp (.snd .nat .nat) (.comp (.snd (.prod A .nat) (.prod .nat .nat)) (.fst _ .nat))
    let yY : RMor Y .nat := .snd _ .nat
    have hR1 : MorEq (.comp (.pair (.fst A (.prod .nat .nat)) (.comp (.fst .nat .nat) (.snd A (.prod .nat .nat))))
        (.comp (.compLeft A (.prod .nat .nat) .nat) (.fst _ .nat))) (.pair aY xY) :=
      .trans (.compCongr (.refl _) (.trans (.pairComp _ _ _) (.pairCongr (.compAssoc _ _ _) (.refl _))))
        (.trans (.pairComp _ _ _) (.pairCongr (.fstPair _ _) (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.sndPair _ _)))))
    have hR2 : MorEq (.comp (.compLeft A .nat .nat) (.prodL m2)) (.pair aY yY) := by
      have hm2 : MorEq (.comp m2 (.fst _ .nat)) (.pair aY y'Y) :=
        .trans (.compAssoc _ _ _)
          (.trans (.compCongr (.refl _) (.trans (.pairComp _ _ _) (.pairCongr (.compAssoc _ _ _) (.refl _))))
            (.trans (.pairComp _ _ _) (.pairCongr (.fstPair _ _) (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.sndPair _ _))))))
      exact .trans (.pairComp _ _ _)
        (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstProdL m2))
          (.trans (.compCongr (.refl _) hm2) (.fstPair _ _)))) (.sndProdL m2))
    have hEqS : MorEq (.comp (.prodL .succ) (.comp (.compRight A .nat .nat) (.prodL m2)))
        (.pair (.comp .succ yY) y'Y) := by
      have hm2 : MorEq (.comp m2 (.fst _ .nat)) (.pair aY y'Y) :=
        .trans (.compAssoc _ _ _)
          (.trans (.compCongr (.refl _) (.trans (.pairComp _ _ _) (.pairCongr (.compAssoc _ _ _) (.refl _))))
            (.trans (.pairComp _ _ _) (.pairCongr (.fstPair _ _) (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.sndPair _ _))))))
      exact .trans (.compCongr (.refl _) (.trans (.pairComp _ _ _)
          (.pairCongr (.sndProdL m2) (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstProdL m2))
            (.trans (.compCongr (.refl _) hm2) (.sndPair _ _)))))))
        (.prodLPair _ _ .succ)
    let qMul : RPred (.prod Y .nat) :=
      .pull (.pair (.pair (.comp xY (.fst Y .nat)) (.snd Y .nat)) (.comp zY (.fst Y .nat))) mulRel
    have hqY' : MorEq (.comp (.pair (.pair (.comp xY (.fst Y .nat)) (.snd Y .nat)) (.comp zY (.fst Y .nat)))
        (.pair (.id Y) y'Y)) (.comp (.compRight A (.prod .nat .nat) .nat) (.fst _ .nat)) :=
      .trans
        (.trans (.pairComp _ _ _)
          (.pairCongr
            (.trans (.pairComp _ _ _)
              (.trans (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR xY))) (.sndPair _ _))
                (.trans (.symm (.pairComp _ _ _)) (.trans (.compCongr (.pairEta .nat .nat) (.refl _)) (.compIdL _)))))
            (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR zY)))))
        (.symm (.trans (.pairComp _ _ _) (.pairCongr (.refl _) (.compAssoc _ _ _))))
    have hqS : MorEq (.comp (.pair (.pair (.comp xY (.fst Y .nat)) (.snd Y .nat)) (.comp zY (.fst Y .nat)))
        (.pair (.id Y) (.comp .succ yY))) (.comp paSuccCase (.pair (.pair xY yY) zY)) :=
      .trans (.pairComp _ _ _)
        (.trans (.pairCongr
            (.trans (.pairComp _ _ _)
              (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR xY))) (.sndPair _ _)))
            (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR zY))))
          (.symm (.trans (.pairComp _ _ _)
            (.pairCongr (.trans (.pairComp _ _ _)
                (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.fstPair _ _)))
                  (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.trans (.compAssoc _ _ _)
                    (.trans (.compCongr (.refl _) (.fstPair _ _)) (.sndPair _ _)))))))
              (.sndPair _ _)))))
    let dMulSucc : RelProof paTheory (.and (.pull (.fst _ .nat) P) (.pull (.prodL m2) innerS))
        (.pull (.pair (.pair xY yY) zY) mulSuccRHS) :=
      .trans
        (.andIntro
          (.trans (.andElimR _ _) (.trans (.pullMono _ (.andElimR _ _))
            (.trans (.pullCompL _ _ _) (.trans (.pullCompL _ (.prodL .succ) (.eq .nat)) (.pullMorEq hEqS (.eq .nat))))))
          (.trans (.andElimL _ _) (.trans (.pullMono _ (.andElimR _ _))
            (.trans (.pullCompL _ _ mulRel) (.trans (.pullMorEq hqY'.symm mulRel) (.pullCompR _ _ mulRel))))))
        (.trans (eqSubstOn (.comp .succ yY) y'Y qMul)
          (.trans (.pullCompL _ _ mulRel)
            (.trans (.pullMorEq hqS mulRel)
              (.trans (.pullCompR (.pair (.pair xY yY) zY) paSuccCase mulRel)
                (.pullMono (.pair (.pair xY yY) zY) paAxMulSuccL)))))
    let mulBody := RPred.and (.pull (.compLeft (.prod .nat .nat) .nat .nat) mulRel)
      (.pull (.pair (.pair (.snd binOpTy .nat)
          (.comp (.fst .nat .nat) (.comp (.fst (.prod .nat .nat) .nat) (.fst binOpTy .nat))))
        (.comp (.snd (.prod .nat .nat) .nat) (.fst binOpTy .nat))) addRel)
    let dPack2 : RelProof paTheory (.and (.pull (.fst _ .nat) P) (.pull (.prodL m2) innerS))
        (.existsFst (.and (.pull (.fst Y .nat) (.and (.pull (.fst _ .nat) P) (.pull (.prodL m2) innerS)))
          (.pull (.prodL (.pair (.pair xY yY) zY)) mulBody))) :=
      .trans (.andIntro (.refl _) (.trans dMulSucc (.beckChevalleyExists (.pair (.pair xY yY) zY) mulBody)))
        (existsAndR _ _).mp
    let W := RType.prod Y .nat
    let aW : RMor W A := .comp aY (.fst Y .nat)
    let zW : RMor W .nat := .comp zY (.fst Y .nat)
    let xW : RMor W .nat := .comp xY (.fst Y .nat)
    let yW : RMor W .nat := .comp yY (.fst Y .nat)
    let wW : RMor W .nat := .snd Y .nat
    let mTarget1 : RMor W (.prod (.prod A .nat) (.prod .nat .nat)) := .pair (.pair aW wW) (.pair xW yW)
    let mTarget2 : RMor W (.prod (.prod A .nat) (.prod .nat .nat)) := .pair (.pair aW zW) (.pair wW xW)
    have ht1 : MorEq (.comp (.pair (.fst A (.prod .nat .nat)) (.comp (.fst .nat .nat) (.snd A (.prod .nat .nat))))
        (.comp (.compLeft A (.prod .nat .nat) .nat) mTarget1)) (.pair aW xW) :=
      .trans (.compCongr (.refl _) (.trans (.pairComp _ _ _)
          (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.fstPair _ _))) (.sndPair _ _))))
        (.trans (.pairComp _ _ _) (.pairCongr (.fstPair _ _) (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.sndPair _ _)) (.fstPair _ _)))))
    have ht2 : MorEq (.comp (.pair (.fst A (.prod .nat .nat)) (.comp (.snd .nat .nat) (.snd A (.prod .nat .nat))))
        (.comp (.compLeft A (.prod .nat .nat) .nat) mTarget1)) (.pair aW yW) :=
      .trans (.compCongr (.refl _) (.trans (.pairComp _ _ _)
          (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.fstPair _ _))) (.sndPair _ _))))
        (.trans (.pairComp _ _ _) (.pairCongr (.fstPair _ _) (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.sndPair _ _)) (.sndPair _ _)))))
    have htMul : MorEq (.comp (.compRight A (.prod .nat .nat) .nat) mTarget1)
        (.comp (.compLeft (.prod .nat .nat) .nat .nat) (.prodL (.pair (.pair xY yY) zY))) :=
      .trans
        (.trans (.pairComp _ _ _)
          (.pairCongr (.sndPair _ _) (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.sndPair _ _)))))
        (.symm (.trans (.pairComp _ _ _)
          (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstProdL _))
            (.trans (.symm (.compAssoc _ _ _)) (.trans (.compCongr (.fstPair _ _) (.refl _)) (.pairComp _ _ _))))) (.sndProdL _))))
    have htAdd' : MorEq (.comp (.compRight A (.prod .nat .nat) .nat) mTarget2)
        (.pair (.pair wW xW) zW) :=
      .trans (.pairComp _ _ _)
        (.pairCongr (.sndPair _ _) (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.sndPair _ _))))
    have htAddSrc : MorEq (.comp (.pair (.pair (.snd binOpTy .nat)
            (.comp (.fst .nat .nat) (.comp (.fst (.prod .nat .nat) .nat) (.fst binOpTy .nat))))
          (.comp (.snd (.prod .nat .nat) .nat) (.fst binOpTy .nat))) (.prodL (.pair (.pair xY yY) zY)))
        (.pair (.pair wW xW) zW) := by
      have hf : MorEq (.comp (.fst binOpTy .nat) (.prodL (.pair (.pair xY yY) zY)))
          (.pair (.pair xW yW) zW) :=
        .trans (.fstProdL _) (.trans (.pairComp _ _ _) (.pairCongr (.pairComp _ _ _) (.refl _)))
      refine .trans (.pairComp _ _ _) (.pairCongr (.trans (.pairComp _ _ _) (.pairCongr (.sndProdL _) ?_)) ?_)
      · exact .trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.compAssoc _ _ _))
          (.trans (.compCongr (.refl _) (.trans (.compCongr (.refl _) hf) (.fstPair _ _))) (.fstPair _ _)))
      · exact .trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) hf) (.sndPair _ _))
    have htL1 : MorEq (.comp (.pair (.fst A (.prod .nat .nat)) (.comp (.fst .nat .nat) (.snd A (.prod .nat .nat))))
        (.comp (.compLeft A (.prod .nat .nat) .nat) mTarget2)) (.comp (.fst (.prod A .nat) (.prod .nat .nat)) mTarget1) :=
      .trans (.compCongr (.refl _) (.trans (.pairComp _ _ _)
          (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.fstPair _ _))) (.sndPair _ _))))
        (.trans (.pairComp _ _ _) (.trans (.pairCongr (.fstPair _ _)
            (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.sndPair _ _)) (.fstPair _ _))))
          (.symm (.fstPair _ _))))
    have htL2 : MorEq (.comp (.pair (.fst A (.prod .nat .nat)) (.comp (.snd .nat .nat) (.snd A (.prod .nat .nat))))
        (.comp (.compLeft A (.prod .nat .nat) .nat) mTarget2)) (.pair aW xW) :=
      .trans (.compCongr (.refl _) (.trans (.pairComp _ _ _)
          (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.fstPair _ _))) (.sndPair _ _))))
        (.trans (.pairComp _ _ _) (.pairCongr (.fstPair _ _)
          (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.sndPair _ _)) (.sndPair _ _)))))
    have hFstFinal : MorEq (.comp (.fst (.prod A .nat) (.prod .nat .nat)) mTarget2)
        (.comp (.fst (.prod A .nat) (.prod .nat .nat)) (.comp (.fst _ .nat) (.fst Y .nat))) :=
      .trans (.fstPair _ _)
        (.trans (.pairCongr (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.compAssoc _ _ _)))
            (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.compAssoc _ _ _))))
          (.trans (.symm (.pairComp (.fst A .nat) (.snd A .nat) _))
            (.trans (.compCongr (.pairEta A .nat) (.refl _)) (.compIdL _))))
    let innerMul := RPred.and (.pull (.compLeft A (.prod .nat .nat) .nat) (pairRel R₁ R₂))
      (.pull (.compRight A (.prod .nat .nat) .nat) mulRel)
    let outerBody := RPred.and (.pull (.compLeft A (.prod .nat .nat) .nat) (pairRel (.existsFst innerMul) R₁))
      (.pull (.compRight A (.prod .nat .nat) .nat) addRel)
    let srcW : RPred W :=
      .and (.pull (.fst Y .nat) (.and (.pull (.fst _ .nat) P) (.pull (.prodL m2) innerS)))
           (.pull (.prodL (.pair (.pair xY yY) zY)) mulBody)
    let dR1W : RelProof paTheory srcW (.pull (.pair aW xW) R₁) :=
      .trans (.andElimL _ _) (.trans (.pullMono _ (.trans (.andElimL _ _) (.trans (.pullMono _ (.trans (.andElimL _ _) (.pullMono _ (.andElimL _ _))))
        (.trans (.pullCompL _ _ _) (.trans (.pullCompL _ _ R₁) (.pullMorEq hR1 R₁))))))
        (.trans (.pullCompL _ _ R₁) (.pullMorEq (.pairComp _ _ _) R₁)))
    let dR2W : RelProof paTheory srcW (.pull (.pair aW yW) R₂) :=
      .trans (.andElimL _ _) (.trans (.pullMono _ (.trans (.andElimR _ _) (.trans (.pullMono _ (.andElimL _ _))
        (.trans (.pullCompL _ _ R₂) (.pullMorEq hR2 R₂)))))
        (.trans (.pullCompL _ _ R₂) (.pullMorEq (.pairComp _ _ _) R₂)))
    let dMulW : RelProof paTheory srcW (.pull mTarget1 innerMul) :=
      .trans
        (.andIntro
          (.trans (.andIntro (.trans dR1W (.trans (.pullMorEq ht1.symm R₁) (.pullCompR _ _ R₁)))
              (.trans dR2W (.trans (.pullMorEq ht2.symm R₂) (.pullCompR _ _ R₂))))
            (.trans (.pullAndL _ _ _) (.pullCompR mTarget1 _ (pairRel R₁ R₂))))
          (.trans (.andElimR _ _) (.trans (.pullMono _ (.andElimL _ _))
            (.trans (.pullCompL _ _ mulRel) (.trans (.pullMorEq htMul.symm mulRel) (.pullCompR mTarget1 _ mulRel))))))
        (.pullAndL mTarget1 _ _)
    let dOuter : RelProof paTheory srcW
        (.pull (.fst Y .nat) (.pull (.fst _ .nat) (.pull (.fst (.prod A .nat) (.prod .nat .nat)) (.existsFst outerBody)))) :=
      .trans
        (.andIntro
          (.trans
            (.andIntro
              (.trans dMulW (.trans (.pullMono mTarget1 (.existsUnit innerMul))
                (.trans (.pullCompL mTarget1 _ _) (.trans (.pullMorEq htL1.symm _) (.pullCompR _ _ _)))))
              (.trans dR1W (.trans (.pullMorEq htL2.symm R₁) (.pullCompR _ _ R₁))))
            (.trans (.pullAndL _ _ _) (.pullCompR mTarget2 _ _)))
          (.trans (.andElimR _ _) (.trans (.pullMono _ (.andElimR _ _))
            (.trans (.pullCompL _ _ addRel)
              (.trans (.pullMorEq (.trans htAddSrc htAdd'.symm) addRel) (.pullCompR mTarget2 _ addRel))))))
        (.trans (.pullAndL mTarget2 _ _)
          (.trans (.pullMono mTarget2 (.existsUnit outerBody))
            (.trans (.pullCompL mTarget2 _ _)
              (.trans (.pullMorEq hFstFinal _)
                (.trans (.pullCompR _ (.fst (.prod A .nat) (.prod .nat .nat)) _)
                  (.pullCompR (.fst Y .nat) (.fst _ .nat) _))))))
    exact .existsIntro (.trans hUnpack (.existsIntro (.trans dPack2 (.existsIntro dOuter))))
  | n, _, .paInduct φ => by
    -- Arbitrary-parameter induction!
    -- Context `A = natVec n`.
    -- `H := substForm0 .zero φ ∧ ∀ (φ → substForm (succVar0 n) φ)`.
    -- Prove `top ≤ (pull fst H) → translateForm φ` on `A × Nat` using `RelProof.natParamSndInduct`!
    let A := natVec n
    let P := translateForm φ
    let H0 := translateForm (substForm0 .zero φ)
    let Hs := translateForm (.all (.impl φ (substForm (succVar0 n) φ)))
    let H := RPred.and H0 Hs
    let Q : RPred (.prod A .nat) := .impl (.pull (.fst A .nat) H) P
    have hBase : RelProof paTheory (.pull (.snd A .nat) .zero) Q := by
      refine .implIntro ?_
      -- We have `y = 0` and `H0 = ∃ y', (0 = y') ∧ P(v, y')`.
      let h1 : RelProof paTheory (.and (.pull (.snd A .nat) .zero) (.pull (.fst A .nat) H))
          (.and (.pull (.snd A .nat) .zero)
            (.pull (.fst A .nat) (.existsFst (.and (.graph (.constNat A 0)) P)))) :=
        .andMono (.refl _) (.pullMono (.fst A .nat) (.trans (.andElimL H0 Hs) (translateFormSubst0 .zero φ).mp))
      let Y := RType.prod (.prod A .nat) .nat
      let aY : RMor Y A := .comp (.fst A .nat) (.fst (.prod A .nat) .nat)
      let y1 : RMor Y .nat := .comp (.snd A .nat) (.fst (.prod A .nat) .nat)
      let y2 : RMor Y .nat := .snd (.prod A .nat) .nat
      let z0 : RMor Y .nat := .constNat Y 0
      have hG : MorEq (.comp (.prodL (.constNat A 0)) (.prodL (.fst A .nat))) (.pair z0 y2) :=
        .trans (.prodLComp _ _) (.pairCongr (.trans (.compAssoc _ _ _) (.constComp 0 _)) (.refl _))
      have hZ : MorEq (.comp (.snd A .nat) (.fst (.prod A .nat) .nat)) y1 := .refl _
      let qP : RPred (.prod Y .nat) := .pull (.pair (.comp aY (.fst Y .nat)) (.snd Y .nat)) P
      have hq2 : MorEq (.comp (.pair (.comp aY (.fst Y .nat)) (.snd Y .nat)) (.pair (.id Y) y2)) (.prodL (.fst A .nat)) :=
        .trans (.pairComp _ _ _)
          (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR aY))) (.sndPair _ _))
      have hq1 : MorEq (.comp (.pair (.comp aY (.fst Y .nat)) (.snd Y .nat)) (.pair (.id Y) y1)) (.fst (.prod A .nat) .nat) :=
        .trans (.pairComp _ _ _)
          (.trans (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR aY))) (.sndPair _ _))
            (.trans (.symm (.pairComp _ _ _)) (.trans (.compCongr (.pairEta A .nat) (.refl _)) (.compIdL _))))
      let dEq : RelProof paTheory
          (.and (.pull (.fst (.prod A .nat) .nat) (.pull (.snd A .nat) .zero))
            (.pull (.prodL (.fst A .nat)) (.and (.graph (.constNat A 0)) P)))
          (.pull (.pair y1 y2) (.eq .nat)) :=
        .trans
          (.andIntro
            (.trans (.andElimL _ _) (.trans (.pullCompL _ (.snd A .nat) .zero) (zeroToEq0 y1)))
            (.trans (.andElimR _ _) (.trans (.pullMono _ (.andElimL _ _))
              (.trans (.pullCompL _ (.prodL (.constNat A 0)) (.eq .nat)) (.pullMorEq hG (.eq .nat))))))
          (eqTransOn y1 z0 y2)
      exact .trans h1
        (.trans (.andMono (.refl _) (.beckChevalleyExists (.fst A .nat) _))
          (.trans (existsAndR _ _).mp
            (.existsIntro
              (.trans
                (.andIntro dEq
                  (.trans (.andElimR _ _) (.trans (.pullMono _ (.andElimR _ _))
                    (.trans (.pullMorEq hq2.symm P) (.pullCompR _ _ P)))))
                (.trans (eqSubstOn y1 y2 qP) (.trans (.pullCompL _ _ P) (.pullMorEq hq1 P)))))))
    have hStep : RelProof paTheory Q (.pull (.prodR .succ) Q) := by
      refine .trans ?_ (.pullImplL (.prodR .succ) (.pull (.fst A .nat) H) P)
      refine .implIntro ?_
      have hH : MorEq (.comp (.fst A .nat) (.prodR .succ)) (.fst A .nat) := .fstProdR .succ
      let hH0 : RelProof paTheory (.and Q (.pull (.prodR .succ) (.pull (.fst A .nat) H)))
          (.pull (.fst A .nat) H) :=
        .trans (.andElimR _ _) (.trans (.pullCompL (.prodR .succ) (.fst A .nat) H) (.pullMorEq hH H))
      let hP : RelProof paTheory (.and Q (.pull (.prodR .succ) (.pull (.fst A .nat) H))) P :=
        .trans (.andIntro (.andElimL _ _) hH0) (.mp (.pull (.fst A .nat) H) P)
      let hImp : RelProof paTheory (.and Q (.pull (.prodR .succ) (.pull (.fst A .nat) H)))
          (.impl P (.pull (.prodR .succ) P)) :=
        .trans hH0
          (.trans (.pullMono (.fst A .nat) (.andElimR H0 Hs))
            (.trans (.forallCounit (.impl P (translateForm (substForm (succVar0 n) φ))))
              (.implMono (.refl P) (translateFormSuccVar0 φ).mp)))
      exact .trans (.andIntro hImp hP) (.mp P (.pull (.prodR .succ) P))
    have hAll : RelProof paTheory (.top (.prod A .nat)) Q :=
      .natParamSndInduct paAxExh paAxGen hBase hStep
    exact .implIntro (.implIntro (.forallIntro
      (.trans
        (.andIntro (.topIntro _)
          (.pullMono (.fst A .nat)
            (.andIntro (.trans (.andElimL _ _) (.andElimR _ _)) (.andElimR _ _))))
        (.implElim hAll))))

/-! ## Semantic faithfulness in `Hstar.Observation.Completion` -/

private theorem translateTerm_prop_iff {n : ℕ} (t : PATerm n) (v : (natVec n).Carrier) (y : ℕ) :
    (translateTerm t).prop paEnv (v, y) ↔ evalTerm (vecToFin n v) t = y := by
  induction t generalizing y with
  | var i => exact by simp [translateTerm, RPred.graph, RPred.prop, RMor.fn, RMor.prodL, projVar_fn, evalTerm]
  | zero => simp [translateTerm, RPred.graph, RPred.prop, RMor.fn, RMor.prodL, evalTerm]
  | succ t ih =>
    simp only [translateTerm, RPred.relComp, RPred.prop, RPred.graph, RMor.fn, RMor.compLeft,
      RMor.compRight, RMor.prodL, evalTerm]
    constructor
    · rintro ⟨w, hw, hwy⟩; rw [(ih w).mp hw]; exact hwy
    · intro h; exact ⟨evalTerm (vecToFin n v) t, (ih _).mpr rfl, h⟩
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [translateTerm, RPred.relComp, pairRel, addRel, RPred.prop, RMor.fn, RMor.compLeft,
      RMor.compRight, paEnv, paProp, addSym, ↓reduceIte, evalTerm]
    constructor
    · rintro ⟨⟨w₁, w₂⟩, ⟨h1, h2⟩, hadd⟩
      rw [(ih₁ w₁).mp h1, (ih₂ w₂).mp h2]; exact hadd
    · intro h
      exact ⟨(evalTerm (vecToFin n v) t₁, evalTerm (vecToFin n v) t₂),
        ⟨(ih₁ _).mpr rfl, (ih₂ _).mpr rfl⟩, h⟩
  | mul t₁ t₂ ih₁ ih₂ =>
    simp only [translateTerm, RPred.relComp, pairRel, mulRel, RPred.prop, RMor.fn, RMor.compLeft,
      RMor.compRight, paEnv, paProp, addSym, mulSym, evalTerm]
    constructor
    · rintro ⟨⟨w₁, w₂⟩, ⟨h1, h2⟩, hmul⟩
      simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hmul
      rw [(ih₁ w₁).mp h1, (ih₂ w₂).mp h2]; exact hmul
    · intro h
      refine ⟨(evalTerm (vecToFin n v) t₁, evalTerm (vecToFin n v) t₂),
        ⟨(ih₁ _).mpr rfl, (ih₂ _).mpr rfl⟩, ?_⟩
      simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
      exact h

/-- **Exact semantic faithfulness of the PA translation in `Hstar.Observation.Completion`:**
the relational predicate `translateForm φ` evaluated in `paEnv` holds on `v` if and only if
the arithmetic formula `φ` holds in the standard model `ℕ` under `vecToFin n v`. -/
theorem translateForm_prop_iff : {n : ℕ} → (φ : PAForm n) → (v : (natVec n).Carrier) →
    (translateForm φ).prop paEnv v ↔ evalForm (vecToFin n v) φ
  | _, .eq t₁ t₂, v => by
    simp only [translateForm, relImg, pairRel, RPred.prop, RMor.fn, evalForm]
    constructor
    · rintro ⟨⟨y₁, y₂⟩, ⟨h1, h2⟩, heq⟩
      rw [(translateTerm_prop_iff t₁ v y₁).mp h1, (translateTerm_prop_iff t₂ v y₂).mp h2]
      exact heq
    · intro h
      exact ⟨(evalTerm (vecToFin _ v) t₁, evalTerm (vecToFin _ v) t₂),
        ⟨(translateTerm_prop_iff t₁ v _).mpr rfl, (translateTerm_prop_iff t₂ v _).mpr rfl⟩, h⟩
  | _, .bot, _ => Iff.rfl
  | _, .impl φ ψ, v =>
    imp_congr (translateForm_prop_iff φ v) (translateForm_prop_iff ψ v)
  | n, .all φ, v => by
    simp only [translateForm, RPred.prop, evalForm]
    refine forall_congr' fun k => ?_
    exact translateForm_prop_iff φ (v, k)

/-- **End-to-end semantic soundness of PA via `RelProof` and `Hstar.Observation.Completion`:**
every PA theorem `d : PADeriv φ` holds in the standard model `ℕ`, certified purely
through `interpretPA`, `RelProof.sound`, `paTheory_models`, and `translateForm_prop_iff`. -/
theorem pa_sound_in_completion {n : ℕ} {φ : PAForm n} (d : PADeriv φ) (v : Fin n → ℕ) :
    evalForm v φ := by
  have hsem := (interpretPA d).sound paTheory_models
  have hprop := (((RPred.top (natVec n)).classifies paEnv).le_iff
    ((translateForm φ).classifies paEnv)).mpr hsem
  have h := (translateForm_prop_iff φ (finToVec n v)).mp (hprop (finToVec n v) trivial)
  rwa [vecToFin_finToVec] at h

end Hstar.Observation.Completion.Peano
