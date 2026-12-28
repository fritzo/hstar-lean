module

public import Hstar.Oracle.RelationalHorn
import Hstar.Oracle.CompletedOrder

/-! # Operational Horn derivation of Ackermann totality (no totality axioms!)

Eliminates all three totality axioms of `AckermannDerivation.lean` and both
built-in Peano induction primitives of `HornCalculus.lean`:

- Starts from the pure SKJ combinator `Restricted.ackFix`, interpreted via the
  general program evaluation relation `evalAck = evalClass (Nat × Nat) Nat ackFix`.
- Totality `totAck := RPred.existsFst evalAck` is a **derived** predicate.
- `ackOpTheory` contains only the 2 ground Peano certificates (`peanoTheory`)
  plus 3 pure 1-step operational evaluation axioms for `evalAck` (expressed via
  `graph` and relational composition `stepInner ; evalAck`, with zero `totAck`,
  zero `∀`, and zero `∃` in the operational axioms).
- Derives all three totality clauses internally via relational composition and
  existential reasoning, then applies `RelProof.natLexInduct` (itself derived
  syntactically from first-class `igInduct`) to prove `top ≤ totAck`, concluding
  `ackFix_total_from_op_horn` via `RelProof.sound`.
- Mechanically pins exact rule steps (`steps`), endpoint predicate width
  (`predWidth`), and full subterm width (`termWidth`) by kernel `rfl`.
-/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion.RelHorn

open Hstar.Observation.Completion
open Hstar.ClosedLambda Hstar.TestingLogic Hstar.TestingLogic.Testable
open Hstar.PartrecCompiler (num)
open Restricted

local notation "I" => embed (Algebra.denote Term.identity)

/-! ## Operational Ackermann theory (2 Peano certificates + 3 operational evaluation rules) -/

abbrev natProdTy : RType := .prod .nat .nat
abbrev evalTy : RType := .prod natProdTy .nat

/-- Atomic relation symbol `0`: exact program evaluation `evalAck((m, n), k) ↔ ackFix(m, n) = k`. -/
def evalAck : RPred evalTy := .atom 0 evalTy

/-- Derived totality predicate `Total(ackFix, (m, n)) = ∃ k, Eval(ackFix, (m, n), k)`. -/
def totAck : RPred natProdTy := .existsFst evalAck

/-- Morphisms on `Nat × Nat`. -/
def stepFstMor : RMor natProdTy natProdTy := .prodL .succ
def stepSndMor : RMor natProdTy natProdTy := .prodR .succ
def toOneMor : RMor natProdTy natProdTy := .prodR (.constNat .nat 1)
def succSndMor : RMor natProdTy .nat := .comp .succ (.snd .nat .nat)

/-- Inner recursive step relation `stepInner : Rel(Nat × Nat, Nat × Nat)`:
`stepInner((m, n), (m', k)) ↔ m = m' ∧ evalAck((m + 1, n), k)`. -/
def matchFstMor : RMor (.prod natProdTy natProdTy) natProdTy :=
  .pair (.comp (.fst .nat .nat) (.fst natProdTy natProdTy))
    (.comp (.fst .nat .nat) (.snd natProdTy natProdTy))

def innerEvalMor : RMor (.prod natProdTy natProdTy) evalTy :=
  .pair (.comp stepFstMor (.fst natProdTy natProdTy))
    (.comp (.snd .nat .nat) (.snd natProdTy natProdTy))

def stepInner : RPred (.prod natProdTy natProdTy) :=
  .and (.pull matchFstMor (.eq .nat)) (.pull innerEvalMor evalAck)

/-- The 3 pure operational 1-step evaluation axioms of `ackFix`:
1. `ackFix(0, n) = n + 1`: `m = 0 ∧ graph(succ ∘ snd) ≤ evalAck`.
2. `ackFix(m + 1, 0) = ackFix(m, 1)`: `n = 0 ∧ pull(prodL toOne) evalAck ≤ pull(prodL stepFst) evalAck`.
3. `ackFix(m + 1, n + 1) = ackFix(m, ackFix(m + 1, n))`:
   `(stepInner ; evalAck) ≤ pull(prodL (stepFst ∘ stepSnd)) evalAck`. -/
def opAx1Lhs : RPred evalTy :=
  .and (.pull (.fst natProdTy .nat) (.pull (.fst .nat .nat) .zero)) (.graph succSndMor)

def opAx2Lhs : RPred evalTy :=
  .and (.pull (.fst natProdTy .nat) (.pull (.snd .nat .nat) .zero)) (.pull (.prodL toOneMor) evalAck)

def opAx2Rhs : RPred evalTy :=
  .pull (.prodL stepFstMor) evalAck

def opAx3Lhs : RPred evalTy :=
  .relComp stepInner evalAck

def opAx3Rhs : RPred evalTy :=
  .pull (.prodL (.comp stepFstMor stepSndMor)) evalAck

/-- Full operational Ackermann theory: 2 ground Peano certificates + 3 operational rules. -/
def ackOpTheory : RelTheory :=
  peanoTheory ++
  [ ⟨evalTy, (opAx1Lhs, evalAck)⟩
  , ⟨evalTy, (opAx2Lhs, opAx2Rhs)⟩
  , ⟨evalTy, (opAx3Lhs, opAx3Rhs)⟩
  ]

theorem mem_peanoExh :
    ⟨.nat, (.top .nat, .or .zero (.existsFst .predRel))⟩ ∈ ackOpTheory :=
  List.mem_cons_self

theorem mem_peanoGen :
    ⟨.nat, (.top .nat, .ig (.top .nat) .predRel)⟩ ∈ ackOpTheory :=
  List.mem_cons_of_mem _ List.mem_cons_self

theorem mem_opAx1 : ⟨evalTy, (opAx1Lhs, evalAck)⟩ ∈ ackOpTheory :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem mem_opAx2 : ⟨evalTy, (opAx2Lhs, opAx2Rhs)⟩ ∈ ackOpTheory :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

theorem mem_opAx3 : ⟨evalTy, (opAx3Lhs, opAx3Rhs)⟩ ∈ ackOpTheory :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self)))

/-! ## Helper: Frobenius existential elimination `p ∧ ∃ q ≤ r` -/

/-- Derived syntactic Frobenius rule: from `π₁* p ∧ q ≤ π₁* r`, derive `p ∧ ∃_{π₁} q ≤ r`. -/
def RelProof.andExistsElim {Γ : RelTheory} {A B : RType} {p r : RPred A} {q : RPred (.prod A B)}
    (d : RelProof Γ (.and (.pull (.fst A B) p) q) (.pull (.fst A B) r)) :
    RelProof Γ (.and p (.existsFst q)) r :=
  .trans (.andComm p (.existsFst q))
    (.implElim (.existsIntro
      (.trans (.implIntro (.trans (.andComm q (.pull (.fst A B) p)) d))
        (.pullImplL (.fst A B) p r))))

/-! ## Internal syntactic derivations of the 3 Ackermann totality clauses -/

/-- **Internal Derivation 1:** `pullFst zero ≤ totAck` derived from `opAx1` + `graphTotal`. -/
def deriveAckAx1 : RelProof ackOpTheory (.pull (.fst .nat .nat) .zero) totAck :=
  let z₁ := RPred.pull (.fst .nat .nat) .zero
  .trans (.andIntro (.refl z₁) (.trans (.topIntro z₁) (.graphTotal succSndMor)))
    (.andExistsElim (.trans (.ax mem_opAx1) (.existsUnit evalAck)))

/-- **Internal Derivation 2:** `pullSnd zero ∧ pull toOne totAck ≤ pull stepFst totAck`
derived from `opAx2` + Beck-Chevalley for `∃`. -/
def deriveAckAx2 :
    RelProof ackOpTheory
      (.and (.pull (.snd .nat .nat) .zero) (.pull toOneMor totAck))
      (.pull stepFstMor totAck) :=
  let z₂ := RPred.pull (.snd .nat .nat) .zero
  let hBC : RelProof ackOpTheory (.pull toOneMor totAck)
      (.existsFst (.pull (.prodL toOneMor) evalAck)) :=
    .beckChevalleyExists toOneMor evalAck
  let hStep : RelProof ackOpTheory opAx2Rhs (.pull (.fst natProdTy .nat) (.pull stepFstMor totAck)) :=
    .trans (.pullMono (.prodL stepFstMor) (.existsUnit evalAck))
      (.trans (.pullCompL (.prodL stepFstMor) (.fst natProdTy .nat) totAck)
        (.trans (.pullMorEq (.fstProdL stepFstMor) totAck)
          (.pullCompR (.fst natProdTy .nat) stepFstMor totAck)))
  .trans (.andMono (.refl z₂) hBC)
    (.andExistsElim (.trans (.ax mem_opAx2) hStep))

/-- Morphism `((m, n), k) ↦ (m, k)` instantiating the outer recursive call. -/
def pairFstKMor : RMor evalTy natProdTy :=
  .pair (.comp (.fst .nat .nat) (.fst natProdTy .nat)) (.snd natProdTy .nat)

/-- Witness morphism `(((m, n), k), v) ↦ (((m, n), v), (m, k))` feeding `stepInner ; evalAck`. -/
def witnessMor : RMor (.prod evalTy .nat) (.prod evalTy natProdTy) :=
  .pair (.pair (.comp (.fst natProdTy .nat) (.fst evalTy .nat)) (.snd evalTy .nat))
    (.comp pairFstKMor (.fst evalTy .nat))

/-- Syntactic `MorEq` certificates for `deriveAckAx3` (zero Lean `Prop` side conditions!). -/
def morEqFstPairFstK :
    MorEq (.comp (.fst .nat .nat) (.fst natProdTy .nat))
      (.comp (.fst .nat .nat) pairFstKMor) :=
  .symm (.fstPair (.comp (.fst .nat .nat) (.fst natProdTy .nat)) (.snd natProdTy .nat))

def morEqMatchWitness :
    MorEq (.comp (.diag .nat) (.comp (.fst .nat .nat) (.comp (.fst natProdTy .nat) (.fst evalTy .nat))))
      (.comp matchFstMor (.comp (.compLeft natProdTy natProdTy .nat) witnessMor)) :=
  let pMN : RMor (.prod evalTy .nat) natProdTy := .comp (.fst natProdTy .nat) (.fst evalTy .nat)
  let pM : RMor (.prod evalTy .nat) .nat := .comp (.fst .nat .nat) pMN
  let pV : RMor (.prod evalTy .nat) .nat := .snd evalTy .nat
  let pMK : RMor (.prod evalTy .nat) natProdTy := .comp pairFstKMor (.fst evalTy .nat)
  let hFstW : MorEq (.comp (.fst evalTy natProdTy) witnessMor) (.pair pMN pV) :=
    .fstPair (.pair pMN pV) pMK
  let hSndW : MorEq (.comp (.snd evalTy natProdTy) witnessMor) pMK :=
    .sndPair (.pair pMN pV) pMK
  let hCompLeftW : MorEq (.comp (.compLeft natProdTy natProdTy .nat) witnessMor) (.pair pMN pMK) :=
    .trans (.pairComp (.comp (.fst natProdTy .nat) (.fst evalTy natProdTy))
        (.snd evalTy natProdTy) witnessMor)
      (.pairCongr
        (.trans (.compAssoc (.fst natProdTy .nat) (.fst evalTy natProdTy) witnessMor)
          (.trans (.compCongr (.refl _) hFstW) (.fstPair pMN pV)))
        hSndW)
  let hFstLeft : MorEq (.comp (.fst .nat .nat) (.comp (.fst natProdTy natProdTy) (.pair pMN pMK))) pM :=
    .compCongr (.refl (.fst .nat .nat)) (.fstPair pMN pMK)
  let hSndLeft : MorEq (.comp (.fst .nat .nat) (.comp (.snd natProdTy natProdTy) (.pair pMN pMK))) pM :=
    .trans (.compCongr (.refl (.fst .nat .nat)) (.sndPair pMN pMK))
      (.trans (.symm (.compAssoc (.fst .nat .nat) pairFstKMor (.fst evalTy .nat)))
        (.trans (.compCongr (.symm morEqFstPairFstK) (.refl (.fst evalTy .nat)))
          (.compAssoc (.fst .nat .nat) (.fst natProdTy .nat) (.fst evalTy .nat))))
  let hRhs : MorEq (.comp matchFstMor (.comp (.compLeft natProdTy natProdTy .nat) witnessMor))
      (.pair pM pM) :=
    .trans (.compCongr (.refl matchFstMor) hCompLeftW)
      (.trans (.pairComp (.comp (.fst .nat .nat) (.fst natProdTy natProdTy))
          (.comp (.fst .nat .nat) (.snd natProdTy natProdTy)) (.pair pMN pMK))
        (.pairCongr
          (.trans (.compAssoc (.fst .nat .nat) (.fst natProdTy natProdTy) (.pair pMN pMK)) hFstLeft)
          (.trans (.compAssoc (.fst .nat .nat) (.snd natProdTy natProdTy) (.pair pMN pMK)) hSndLeft)))
  let hLhs : MorEq (.comp (.diag .nat) pM) (.pair pM pM) :=
    .trans (.pairComp (.id .nat) (.id .nat) pM) (.pairCongr (.compIdL pM) (.compIdL pM))
  .trans hLhs (.symm hRhs)

def morEqInnerWitness :
    MorEq (.comp (.prodL stepFstMor) (.fst evalTy .nat))
      (.comp innerEvalMor (.comp (.compLeft natProdTy natProdTy .nat) witnessMor)) :=
  let pMN : RMor (.prod evalTy .nat) natProdTy := .comp (.fst natProdTy .nat) (.fst evalTy .nat)
  let pK : RMor (.prod evalTy .nat) .nat := .comp (.snd natProdTy .nat) (.fst evalTy .nat)
  let pV : RMor (.prod evalTy .nat) .nat := .snd evalTy .nat
  let pMK : RMor (.prod evalTy .nat) natProdTy := .comp pairFstKMor (.fst evalTy .nat)
  let hFstW : MorEq (.comp (.fst evalTy natProdTy) witnessMor) (.pair pMN pV) :=
    .fstPair (.pair pMN pV) pMK
  let hSndW : MorEq (.comp (.snd evalTy natProdTy) witnessMor) pMK :=
    .sndPair (.pair pMN pV) pMK
  let hCompLeftW : MorEq (.comp (.compLeft natProdTy natProdTy .nat) witnessMor) (.pair pMN pMK) :=
    .trans (.pairComp (.comp (.fst natProdTy .nat) (.fst evalTy natProdTy))
        (.snd evalTy natProdTy) witnessMor)
      (.pairCongr
        (.trans (.compAssoc (.fst natProdTy .nat) (.fst evalTy natProdTy) witnessMor)
          (.trans (.compCongr (.refl _) hFstW) (.fstPair pMN pV)))
        hSndW)
  let hLhs : MorEq (.comp (.prodL stepFstMor) (.fst evalTy .nat)) (.pair (.comp stepFstMor pMN) pK) :=
    .trans (.pairComp (.comp stepFstMor (.fst natProdTy .nat)) (.snd natProdTy .nat) (.fst evalTy .nat))
      (.pairCongr (.compAssoc stepFstMor (.fst natProdTy .nat) (.fst evalTy .nat)) (.refl pK))
  let hSndMK : MorEq (.comp (.snd .nat .nat) pMK) pK :=
    .trans (.symm (.compAssoc (.snd .nat .nat) pairFstKMor (.fst evalTy .nat)))
      (.compCongr (.sndPair (.comp (.fst .nat .nat) (.fst natProdTy .nat)) (.snd natProdTy .nat))
        (.refl (.fst evalTy .nat)))
  let hRhs : MorEq (.comp innerEvalMor (.comp (.compLeft natProdTy natProdTy .nat) witnessMor))
      (.pair (.comp stepFstMor pMN) pK) :=
    .trans (.compCongr (.refl innerEvalMor) hCompLeftW)
      (.trans (.pairComp (.comp stepFstMor (.fst natProdTy natProdTy))
          (.comp (.snd .nat .nat) (.snd natProdTy natProdTy)) (.pair pMN pMK))
        (.pairCongr
          (.trans (.compAssoc stepFstMor (.fst natProdTy natProdTy) (.pair pMN pMK))
            (.compCongr (.refl stepFstMor) (.fstPair pMN pMK)))
          (.trans (.compAssoc (.snd .nat .nat) (.snd natProdTy natProdTy) (.pair pMN pMK))
            (.trans (.compCongr (.refl (.snd .nat .nat)) (.sndPair pMN pMK)) hSndMK))))
  .trans hLhs (.symm hRhs)

def morEqRightWitness :
    MorEq (.prodL pairFstKMor)
      (.comp (.compRight natProdTy natProdTy .nat) witnessMor) :=
  let pMN : RMor (.prod evalTy .nat) natProdTy := .comp (.fst natProdTy .nat) (.fst evalTy .nat)
  let pV : RMor (.prod evalTy .nat) .nat := .snd evalTy .nat
  let pMK : RMor (.prod evalTy .nat) natProdTy := .comp pairFstKMor (.fst evalTy .nat)
  let hFstW : MorEq (.comp (.fst evalTy natProdTy) witnessMor) (.pair pMN pV) :=
    .fstPair (.pair pMN pV) pMK
  let hSndW : MorEq (.comp (.snd evalTy natProdTy) witnessMor) pMK :=
    .sndPair (.pair pMN pV) pMK
  .symm
    (.trans (.pairComp (.snd evalTy natProdTy)
        (.comp (.snd natProdTy .nat) (.fst evalTy natProdTy)) witnessMor)
      (.pairCongr hSndW
        (.trans (.compAssoc (.snd natProdTy .nat) (.fst evalTy natProdTy) witnessMor)
          (.trans (.compCongr (.refl _) hFstW) (.sndPair pMN pV)))))

def morEqFinalTarget :
    MorEq (.comp (.fst natProdTy .nat)
        (.comp (.prodL (.comp stepFstMor stepSndMor)) (.comp (.fst evalTy natProdTy) witnessMor)))
      (.comp stepFstMor (.comp stepSndMor (.comp (.fst natProdTy .nat) (.fst evalTy .nat)))) :=
  let pMN : RMor (.prod evalTy .nat) natProdTy := .comp (.fst natProdTy .nat) (.fst evalTy .nat)
  let pV : RMor (.prod evalTy .nat) .nat := .snd evalTy .nat
  let pMK : RMor (.prod evalTy .nat) natProdTy := .comp pairFstKMor (.fst evalTy .nat)
  let hFstW : MorEq (.comp (.fst evalTy natProdTy) witnessMor) (.pair pMN pV) :=
    .fstPair (.pair pMN pV) pMK
  .trans (.symm (.compAssoc (.fst natProdTy .nat) (.prodL (.comp stepFstMor stepSndMor))
      (.comp (.fst evalTy natProdTy) witnessMor)))
    (.trans (.compCongr (.fstProdL (.comp stepFstMor stepSndMor)) hFstW)
      (.trans (.compAssoc (.comp stepFstMor stepSndMor) (.fst natProdTy .nat) (.pair pMN pV))
        (.trans (.compCongr (.refl _) (.fstPair pMN pV))
          (.compAssoc stepFstMor stepSndMor pMN))))

/-- **Internal Derivation 3:**
`pullFst (forallFst totAck) ∧ pull stepFst totAck ≤ pull stepSnd (pull stepFst totAck)`
derived purely syntactically from operational rule `opAx3` (`stepInner ; evalAck`)
via relational composition, `∀` counit, and existential reasoning. -/
def deriveAckAx3 :
    RelProof ackOpTheory
      (.and (.pull (.fst .nat .nat) (.forallFst totAck)) (.pull stepFstMor totAck))
      (.pull stepSndMor (.pull stepFstMor totAck)) :=
  let allTot := RPred.forallFst totAck
  let u := RPred.pull (.fst .nat .nat) allTot
  let target := RPred.pull stepSndMor (.pull stepFstMor totAck)
  -- Step 1: unpack `pull stepFst (existsFst evalAck)` via Beck-Chevalley
  let hBC1 : RelProof ackOpTheory (.pull stepFstMor totAck)
      (.existsFst (.pull (.prodL stepFstMor) evalAck)) :=
    .beckChevalleyExists stepFstMor evalAck
  -- Step 2: in `((m, n), k)`, instantiate `u` at `(m, k)` to get `existsFst (pull (prodL pairFstK) evalAck)`
  let hU_to_exV : RelProof ackOpTheory (.pull (.fst natProdTy .nat) u)
      (.existsFst (.pull (.prodL pairFstKMor) evalAck)) :=
    .trans (.pullCompL (.fst natProdTy .nat) (.fst .nat .nat) allTot)
      (.trans (.pullMorEq morEqFstPairFstK allTot)
        (.trans (.pullCompR pairFstKMor (.fst .nat .nat) allTot)
          (.trans (.pullMono pairFstKMor (.forallCounit totAck))
            (.beckChevalleyExists pairFstKMor evalAck))))
  -- Step 3: in `(((m, n), k), v)`, feed `stepInner ; evalAck` via `witnessMor`
  let pMN : RMor (.prod evalTy .nat) natProdTy := .comp (.fst natProdTy .nat) (.fst evalTy .nat)
  let pM : RMor (.prod evalTy .nat) .nat := .comp (.fst .nat .nat) pMN
  let lhsInner : RPred (.prod evalTy .nat) :=
    .and (.pull (.fst evalTy .nat) (.pull (.prodL stepFstMor) evalAck))
      (.pull (.prodL pairFstKMor) evalAck)
  let hMatch : RelProof ackOpTheory lhsInner
      (.pull witnessMor (.pull (.compLeft natProdTy natProdTy .nat) (.pull matchFstMor (.eq .nat)))) :=
    .trans (.topIntro lhsInner)
      (.trans (.pullTopR pM)
        (.trans (.pullMono pM (.eqRefl .nat))
          (.trans (.pullCompL pM (.diag .nat) (.eq .nat))
            (.trans (.pullMorEq morEqMatchWitness (.eq .nat))
              (.trans (.pullCompR (.comp (.compLeft natProdTy natProdTy .nat) witnessMor) matchFstMor (.eq .nat))
                (.pullCompR witnessMor (.compLeft natProdTy natProdTy .nat) (.pull matchFstMor (.eq .nat))))))))
  let hInnerEv : RelProof ackOpTheory lhsInner
      (.pull witnessMor (.pull (.compLeft natProdTy natProdTy .nat) (.pull innerEvalMor evalAck))) :=
    .trans (.andElimL _ _)
      (.trans (.pullCompL (.fst evalTy .nat) (.prodL stepFstMor) evalAck)
        (.trans (.pullMorEq morEqInnerWitness evalAck)
          (.trans (.pullCompR (.comp (.compLeft natProdTy natProdTy .nat) witnessMor) innerEvalMor evalAck)
            (.pullCompR witnessMor (.compLeft natProdTy natProdTy .nat) (.pull innerEvalMor evalAck)))))
  let hCompLeft : RelProof ackOpTheory lhsInner
      (.pull witnessMor (.pull (.compLeft natProdTy natProdTy .nat) stepInner)) :=
    .trans (.andIntro hMatch hInnerEv)
      (.trans (.pullAndL witnessMor _ _)
        (.pullMono witnessMor (.pullAndL (.compLeft natProdTy natProdTy .nat) _ _)))
  let hCompRight : RelProof ackOpTheory lhsInner
      (.pull witnessMor (.pull (.compRight natProdTy natProdTy .nat) evalAck)) :=
    .trans (.andElimR _ _)
      (.trans (.pullMorEq morEqRightWitness evalAck)
        (.pullCompR witnessMor (.compRight natProdTy natProdTy .nat) evalAck))
  -- Step 4: apply `existsUnit` (forming `stepInner ; evalAck`), `opAx3`, and `existsUnit evalAck`
  let hToOpAx3 : RelProof ackOpTheory lhsInner
      (.pull (.comp (.fst evalTy natProdTy) witnessMor) opAx3Lhs) :=
    .trans (.andIntro hCompLeft hCompRight)
      (.trans (.pullAndL witnessMor _ _)
        (.trans (.pullMono witnessMor (.existsUnit _))
          (.pullCompL witnessMor (.fst evalTy natProdTy) opAx3Lhs)))
  let hToTarget : RelProof ackOpTheory lhsInner
      (.pull (.fst evalTy .nat) (.pull (.fst natProdTy .nat) target)) :=
    .trans hToOpAx3
      (.trans (.pullMono (.comp (.fst evalTy natProdTy) witnessMor) (.ax mem_opAx3))
        (.trans (.pullMono (.comp (.fst evalTy natProdTy) witnessMor)
            (.pullMono (.prodL (.comp stepFstMor stepSndMor)) (.existsUnit evalAck)))
          (.trans (.pullCompL (.comp (.fst evalTy natProdTy) witnessMor)
              (.prodL (.comp stepFstMor stepSndMor)) (.pull (.fst natProdTy .nat) totAck))
            (.trans (.pullCompL (.comp (.prodL (.comp stepFstMor stepSndMor))
                (.comp (.fst evalTy natProdTy) witnessMor)) (.fst natProdTy .nat) totAck)
              (.trans (.pullMorEq morEqFinalTarget totAck)
                (.trans (.pullCompR (.comp stepSndMor pMN) stepFstMor totAck)
                  (.trans (.pullCompR pMN stepSndMor (.pull stepFstMor totAck))
                    (.pullCompR (.fst evalTy .nat) (.fst natProdTy .nat) target))))))))
  -- Step 5: discharge `∃ v` and `∃ k` via two Frobenius `andExistsElim` steps
  let hMid : RelProof ackOpTheory
      (.and (.pull (.fst natProdTy .nat) u) (.pull (.prodL stepFstMor) evalAck))
      (.pull (.fst natProdTy .nat) target) :=
    .trans (.andComm _ _)
      (.trans (.andMono (.refl _) hU_to_exV) (.andExistsElim hToTarget))
  .trans (.andMono (.refl u) hBC1) (.andExistsElim hMid)

/-! ## Full end-to-end operational derivation of `top ≤ totAck` -/

/-- **End-to-end purely syntactic Horn derivation of Ackermann totality:**
uses ONLY the 2 ground Peano certificates and the 3 pure operational 1-step
evaluation axioms of `ackFix` (zero totality axioms, zero built-in Peano
induction primitives, zero Lean `Prop` side conditions). -/
def ackOpTotalityProof : RelProof ackOpTheory (.top natProdTy) totAck :=
  let allTot := RPred.forallFst totAck
  let u := RPred.pull (.fst .nat .nat) allTot
  let z₂ := RPred.pull (.snd .nat .nat) .zero
  -- Link `u ≤ pull toOne totAck` via `∀` counit + `fst ∘ toOne = fst`, then feed `deriveAckAx2`
  let hU_toOne : RelProof ackOpTheory u (.pull toOneMor totAck) :=
    .trans (.pullMorEq (.symm (.fstProdR (.constNat .nat 1))) allTot)
      (.trans (.pullCompR toOneMor (.fst .nat .nat) allTot)
        (.pullMono toOneMor (.forallCounit totAck)))
  let hStepZero : RelProof ackOpTheory (.and z₂ u) (.pull stepFstMor totAck) :=
    .trans (.andMono (.refl z₂) hU_toOne) deriveAckAx2
  RelProof.natLexInduct totAck (.ax mem_peanoExh) (.ax mem_peanoGen)
    deriveAckAx1 hStepZero deriveAckAx3

/-! ## Kernel-checked proof economy metrics (steps, predicate width, full subterm width) -/

theorem deriveAckAx1_steps : deriveAckAx1.steps = 42 := rfl
theorem deriveAckAx1_predWidth : deriveAckAx1.predWidth = 26 := rfl
theorem deriveAckAx1_termWidth : deriveAckAx1.termWidth = 43 := rfl

theorem deriveAckAx2_steps : deriveAckAx2.steps = 32 := rfl
theorem deriveAckAx2_predWidth : deriveAckAx2.predWidth = 22 := rfl
theorem deriveAckAx2_termWidth : deriveAckAx2.termWidth = 38 := rfl

theorem deriveAckAx3_steps : deriveAckAx3.steps = 119 := rfl
set_option maxRecDepth 4096 in
theorem deriveAckAx3_predWidth : deriveAckAx3.predWidth = 70 := rfl
set_option maxRecDepth 4096 in
theorem deriveAckAx3_termWidth : deriveAckAx3.termWidth = 129 := rfl

theorem ackOpTotalityProof_steps : ackOpTotalityProof.steps = 413 := rfl
set_option maxRecDepth 4096 in
theorem ackOpTotalityProof_predWidth : ackOpTotalityProof.predWidth = 193 := rfl
set_option maxRecDepth 4096 in
theorem ackOpTotalityProof_termWidth : ackOpTotalityProof.termWidth = 273 := rfl

/-! ## Semantic validation of `ackOpTheory` (pure 1-step operational unfolding!) -/

/-- Semantic environment interpreting symbol `0` as `evalClass (Nat × Nat) Nat ackFix`. -/
def ackOpEnv : RelEnv where
  prop sym A :=
    match A with
    | .prod (.prod .nat .nat) .nat =>
      if sym = 0 then
        evalProp (DiscreteTestable.prod DiscreteTestable.nat DiscreteTestable.nat).toTestable
          DiscreteTestable.nat.toTestable ackFix
      else fun _ => False
    | _ => fun _ => False
  cls sym A :=
    match A with
    | .prod (.prod .nat .nat) .nat =>
      if sym = 0 then
        evalClass (DiscreteTestable.prod DiscreteTestable.nat DiscreteTestable.nat)
          DiscreteTestable.nat ackFix
      else botClass (RType.prod (.prod .nat .nat) .nat).testable
    | A => botClass A.testable
  valid sym A := by
    cases A with
    | nat => exact classifies_botClass DiscreteTestable.nat
    | prod A₁ A₂ =>
      cases A₁ with
      | nat => exact classifies_botClass _
      | prod B₁ B₂ =>
        cases B₁ with
        | prod _ _ => exact classifies_botClass _
        | nat =>
          cases B₂ with
          | prod _ _ => exact classifies_botClass _
          | nat =>
            cases A₂ with
            | prod _ _ => exact classifies_botClass _
            | nat =>
              dsimp only
              split_ifs
              · exact classifies_evalClass _ _ ackFix
              · exact classifies_botClass _

private theorem ackFix_unfold_pair (m n : ℕ) :
    app ackFix (embed (Algebra.pair (num m) (num n))) =
      app (app (embed ackStep) (embed (Algebra.pair (num m) (num n))))
        (table natLexFilter ackFix (embed (Algebra.pair (num m) (num n)))) := by
  have hd := classifies_testOn (Testable.prod Testable.nat Testable.nat)
  have hpair : (Testable.prod Testable.nat Testable.nat).encode (m, n) =
      Algebra.pair (num m) (num n) := by
    change Algebra.pair (numeral m) (numeral n) = Algebra.pair (num m) (num n)
    rw [Reach.numeral_eq, Reach.numeral_eq]
  unfold ackFix
  conv_lhs => rw [unfold_fix]
  rw [op_apply]
  have hg := hd.guard_apply_encode (embed ackStep) (x := (m, n)) trivial
  rw [hpair] at hg
  rw [hg]

private theorem ackLex_step (a' b' a b : ℕ)
    (h : lexRel (fun i n : ℕ => n = i + 1) (fun i n : ℕ => n = i + 1) (a', b') (a, b)) :
    app (app natLexFilter (embed (Algebra.pair (num a') (num b'))))
      (embed (Algebra.pair (num a) (num b))) = I := by
  have hpair (x y : ℕ) : (Testable.prod Testable.nat Testable.nat).encode (x, y) =
      Algebra.pair (num x) (num y) := by
    change Algebra.pair (numeral x) (numeral y) = Algebra.pair (num x) (num y)
    rw [Reach.numeral_eq, Reach.numeral_eq]
  have hr := filterRel_encode representsRel_natLex (a', b') (a, b)
  rw [ite_eq_left h, hpair, hpair] at hr
  exact hr

private theorem evalAck_prop_iff (m n k : ℕ) :
    evalAck.prop ackOpEnv ((m, n), k) ↔
      app ackFix (embed (Algebra.pair (num m) (num n))) = embed (num k) := by
  change (app ackFix (embed (Algebra.pair (numeral m) (numeral n))) = embed (numeral k)) ↔ _
  rw [Reach.numeral_eq, Reach.numeral_eq, Reach.numeral_eq]

/-- **Semantic validation of `ackOpTheory`:**
the 2 Peano certificates hold generically (`peanoTheory_models`), and the 3
operational `evalAck` axioms hold by pure 1-step unfolding of `ackFix` (zero
`Acc` induction, zero `∀` hypotheses, zero totality premises!). -/
theorem ackOpModels : RelModels ackOpEnv ackOpTheory := by
  intro e he
  simp only [ackOpTheory, peanoTheory, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact peanoTheory_models ackOpEnv _ List.mem_cons_self
  · exact peanoTheory_models ackOpEnv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · -- Op-Axiom 1: `ackFix (0, n) = n + 1`
    rw [← (opAx1Lhs.classifies ackOpEnv).le_iff (evalAck.classifies ackOpEnv)]
    rintro ⟨⟨m, n⟩, k⟩ ⟨hm, hk⟩
    change m = 0 at hm
    change n + 1 = k at hk
    subst hm; subst hk
    rw [evalAck_prop_iff, ackFix_unfold_pair, ackStep_zero]
  · -- Op-Axiom 2: `ackFix (m + 1, 0) = ackFix (m, 1)`
    rw [← (opAx2Lhs.classifies ackOpEnv).le_iff (opAx2Rhs.classifies ackOpEnv)]
    rintro ⟨⟨m, n⟩, k⟩ ⟨hn, h1⟩
    change n = 0 at hn
    subst hn
    change evalAck.prop ackOpEnv ((m, 1), k) at h1
    change evalAck.prop ackOpEnv ((m + 1, 0), k)
    rw [evalAck_prop_iff] at h1 ⊢
    rw [ackFix_unfold_pair, ackStep_succ_zero, table_apply,
      ackLex_step m 1 (m + 1) 0 (.inl rfl), identity_apply]
    exact h1
  · -- Op-Axiom 3: `(stepInner ; evalAck) ≤ pull (prodL (stepFst ∘ stepSnd)) evalAck`
    rw [← (opAx3Lhs.classifies ackOpEnv).le_iff (opAx3Rhs.classifies ackOpEnv)]
    rintro ⟨⟨m, n⟩, v⟩ ⟨⟨m', k⟩, ⟨hm, hinner⟩, houter⟩
    change m = m' at hm
    subst hm
    change evalAck.prop ackOpEnv ((m + 1, n), k) at hinner
    change evalAck.prop ackOpEnv ((m, k), v) at houter
    change evalAck.prop ackOpEnv ((m + 1, n + 1), v)
    rw [evalAck_prop_iff] at hinner houter ⊢
    rw [ackFix_unfold_pair, ackStep_succ_succ]
    have htab1 : app (table natLexFilter ackFix
        (embed (Algebra.pair (num (m + 1)) (num (n + 1)))))
        (embed (Algebra.pair (num (m + 1)) (num n))) = embed (num k) := by
      rw [table_apply, ackLex_step (m + 1) n (m + 1) (n + 1) (.inr ⟨rfl, rfl⟩), identity_apply]
      exact hinner
    rw [htab1]
    have hp : pair (embed (num m)) (embed (num k)) = embed (Algebra.pair (num m) (num k)) := by
      rw [pair, app_embed, app_embed]; rfl
    rw [hp, table_apply, ackLex_step m k (m + 1) (n + 1) (.inl rfl), identity_apply]
    exact houter

/-- **Ackermann Totality from Pure Operational Horn Soundness:**
every pair `(num m, num n)` evaluates under `ackFix` to a finite numeral `num k`,
proved directly from `ackOpTotalityProof.sound ackOpModels` without any totality
axioms, built-in Peano induction primitives, or Lean `Acc` induction. -/
theorem ackFix_total_from_op_horn (m n : ℕ) :
    ∃ k : ℕ, app ackFix (embed (Algebra.pair (num m) (num n))) = embed (num k) := by
  have hsem := ackOpTotalityProof.sound ackOpModels
  have hprop := (((RPred.top natProdTy).classifies ackOpEnv).le_iff
    (totAck.classifies ackOpEnv)).mpr hsem
  obtain ⟨k, hk⟩ := hprop (m, n) trivial
  exact ⟨k, (evalAck_prop_iff m n k).mp hk⟩

end Hstar.Observation.Completion.RelHorn
