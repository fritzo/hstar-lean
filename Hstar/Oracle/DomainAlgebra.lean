module

public import Hstar.Oracle.RelationalHorn

/-! # Layer II fibered domain and relational algebra (conservatively compiled to Layer I)

Defines a compact algebraic calculus over `Nat`-indexed relations
`FRel : Rel((I × X), Y)` and predicates `FPred : Pred(I × X)`, `IPred : Pred(I)`
built around the domain operator `dom R`, fibered sequential composition
`fcomp R S`, input restriction `restrict P R`, and existential inverse image
`dia R Q`:

- `dom (fcomp R S) = dia R (dom S)`
- `dom (restrict P R) = P ∧ dom R`
- `top ≤ dom (graphX m)`
- `param U ∧ dom R ≤ dia R (param U)`

Every Layer-II inference rule (`DomProof`, `IDomProof`, `FRelProof`) is proved
**conservatively derivable** in Layer I (`RelProof` over `peanoTheory` plus
compiled axioms) via explicit proof compilers `compile`, making soundness in
`Hstar.Observation.Completion` an immediate corollary of `RelProof.sound`.

Tracks four kernel-reducible (`rfl`) proof-economy metrics: rule steps (`steps`),
endpoint predicate width (`predWidth`), full subterm width (`termWidth`), and
rarity / maximum intermediate description length in bits (`maxBits`).
-/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion.DomainAlg

open Hstar.Observation.Completion
open Hstar.Observation.Completion.RelHorn

abbrev natProdTy : RType := .prod .nat .nat
abbrev evalTy : RType := .prod natProdTy .nat

/-! ## Layer-II syntax: index morphisms, parameter predicates, fibered predicates and relations -/

/-- Simple total endomorphisms on `Nat` used for parameter/argument reindexing. -/
inductive IMor where
  | id
  | succ
  | const (k : ℕ)
  deriving DecidableEq, Repr

/- Layer-II syntactic objects:
- `IPred`: predicates on the parameter `I = Nat`
- `FPred`: fibered predicates on `I × X = Nat × Nat`
- `FRel`: fibered relations on `(I × X) × Y = (Nat × Nat) × Nat` -/
mutual
  inductive IPred where
    | top
    | zero
    | reidx (m : IMor) (u : IPred)
    | forallX (p : FPred)
    deriving DecidableEq, Repr

  inductive FPred where
    | top
    | zeroI
    | zeroX
    | param (u : IPred)
    | and (p q : FPred)
    | reidxI (m : IMor) (p : FPred)
    | reidxX (m : IMor) (p : FPred)
    | dom (r : FRel)
    | dia (r : FRel) (q : FPred)
    deriving DecidableEq, Repr

  inductive FRel where
    | atom (sym : ℕ)
    | graphX (m : IMor)
    | restrict (p : FPred) (r : FRel)
    | reidxI (m : IMor) (r : FRel)
    | reidxX (m : IMor) (r : FRel)
    | fcomp (r s : FRel)
    deriving DecidableEq, Repr
end

attribute [nolint defsWithUnderscore]
  instDecidableEqIPred.decEq_3 instDecidableEqFPred.decEq_3 instDecidableEqFRel.decEq_3

/-! ## Structural description length (rarity prior `bits(e) = -log2 p(e)`) -/

/-- Structural bit-cost (description length) of an `IMor`. -/
def IMor.bits : IMor → ℕ
  | .id => 2
  | .succ => 2
  | .const k => 2 + k + 1

mutual
  /-- Structural bit-cost of an `IPred` (2 bits per constructor + subterms). -/
  def IPred.bits : IPred → ℕ
    | .top => 2
    | .zero => 2
    | .reidx m u => 2 + m.bits + u.bits
    | .forallX p => 2 + p.bits

  /-- Structural bit-cost of an `FPred` (4 bits per constructor + subterms). -/
  def FPred.bits : FPred → ℕ
    | .top => 4
    | .zeroI => 4
    | .zeroX => 4
    | .param u => 4 + u.bits
    | .and p q => 4 + p.bits + q.bits
    | .reidxI m p => 4 + m.bits + p.bits
    | .reidxX m p => 4 + m.bits + p.bits
    | .dom r => 4 + r.bits
    | .dia r q => 4 + r.bits + q.bits

  /-- Structural bit-cost of an `FRel` (3 bits per constructor + subterms). -/
  def FRel.bits : FRel → ℕ
    | .atom s => 3 + s + 1
    | .graphX m => 3 + m.bits
    | .restrict p r => 3 + p.bits + r.bits
    | .reidxI m r => 3 + m.bits + r.bits
    | .reidxX m r => 3 + m.bits + r.bits
    | .fcomp r s => 3 + r.bits + s.bits
end

/-! ## Compilation to Layer I (`RelHorn.RPred`) -/

def IMor.compile : IMor → RMor .nat .nat
  | .id => .id .nat
  | .succ => .succ
  | .const k => .constNat .nat k

/-- Morphism `((i, x), y) ↦ (i, y)` sharing parameter `i` across fibered calls. -/
def pairFstK : RMor evalTy natProdTy :=
  .pair (.comp (.fst .nat .nat) (.fst natProdTy .nat)) (.snd natProdTy .nat)

/-- Left projection `(((i, x), z), y) ↦ ((i, x), y)` for fibered composition `fcomp`. -/
def fcompL : RMor (.prod evalTy .nat) evalTy :=
  .pair (.comp (.fst natProdTy .nat) (.fst evalTy .nat)) (.snd evalTy .nat)

/-- Right projection `(((i, x), z), y) ↦ ((i, y), z)` for fibered composition `fcomp`. -/
def fcompR : RMor (.prod evalTy .nat) evalTy :=
  .pair
    (.pair (.comp (.fst .nat .nat) (.comp (.fst natProdTy .nat) (.fst evalTy .nat)))
      (.snd evalTy .nat))
    (.comp (.snd natProdTy .nat) (.fst evalTy .nat))

/-- Involution `(((i, x), y), z) ↦ (((i, x), z), y)` swapping existential witnesses. -/
def swapYZ : RMor (.prod evalTy .nat) (.prod evalTy .nat) :=
  .pair
    (.pair (.comp (.fst natProdTy .nat) (.fst evalTy .nat)) (.snd evalTy .nat))
    (.comp (.snd natProdTy .nat) (.fst evalTy .nat))

mutual
  def IPred.compile : IPred → RPred .nat
    | .top => .top .nat
    | .zero => .zero
    | .reidx m u => .pull m.compile u.compile
    | .forallX p => .forallFst p.compile

  def FPred.compile : FPred → RPred natProdTy
    | .top => .top natProdTy
    | .zeroI => .pull (.fst .nat .nat) .zero
    | .zeroX => .pull (.snd .nat .nat) .zero
    | .param u => .pull (.fst .nat .nat) u.compile
    | .and p q => .and p.compile q.compile
    | .reidxI m p => .pull (.prodL m.compile) p.compile
    | .reidxX m p => .pull (.prodR m.compile) p.compile
    | .dom r => .existsFst r.compile
    | .dia r q => .existsFst (.and r.compile (.pull pairFstK q.compile))

  def FRel.compile : FRel → RPred evalTy
    | .atom sym => .atom sym evalTy
    | .graphX m => .graph (.comp m.compile (.snd .nat .nat))
    | .restrict p r => .and (.pull (.fst natProdTy .nat) p.compile) r.compile
    | .reidxI m r => .pull (.prodL (.prodL m.compile)) r.compile
    | .reidxX m r => .pull (.prodL (.prodR m.compile)) r.compile
    | .fcomp r s => .existsFst (.and (.pull fcompL r.compile) (.pull fcompR s.compile))
end

/-- A Layer-II relational theory is a finite list of ground fibered relation inequalities. -/
abbrev DomTheory := List (FRel × FRel)

/-- Layer-I compilation of a Layer-II theory: `peanoTheory` + compiled ground relation axioms. -/
def DomTheory.compile (Γ : DomTheory) : RelTheory :=
  peanoTheory ++ Γ.map fun e => ⟨evalTy, (e.1.compile, e.2.compile)⟩

/-! ## Layer-II derived proof system (`FRelProof`, `DomProof`, `IDomProof`) -/

mutual
  /-- Fibered relation derivations (`R ≤ S`). -/
  inductive FRelProof (Γ : DomTheory) : FRel → FRel → Type where
    | ax {r s : FRel} (h : (r, s) ∈ Γ) : FRelProof Γ r s
    | refl (r : FRel) : FRelProof Γ r r
    | trans {r s t : FRel} : FRelProof Γ r s → FRelProof Γ s t → FRelProof Γ r t

  /-- Fibered predicate derivations (`P ≤ Q` on `I × X`). -/
  inductive DomProof (Γ : DomTheory) : FPred → FPred → Type where
    | refl (p : FPred) : DomProof Γ p p
    | trans {p q r : FPred} : DomProof Γ p q → DomProof Γ q r → DomProof Γ p r
    | topIntro (p : FPred) : DomProof Γ p .top
    | andIntro {r p q : FPred} : DomProof Γ r p → DomProof Γ r q → DomProof Γ r (.and p q)
    | andElimL (p q : FPred) : DomProof Γ (.and p q) p
    | andElimR (p q : FPred) : DomProof Γ (.and p q) q
    | andMono {p₁ p₂ q₁ q₂ : FPred} :
        DomProof Γ p₁ p₂ → DomProof Γ q₁ q₂ → DomProof Γ (.and p₁ q₁) (.and p₂ q₂)
    | domMono {r s : FRel} : FRelProof Γ r s → DomProof Γ (.dom r) (.dom s)
    | domGraph (m : IMor) : DomProof Γ .top (.dom (.graphX m))
    | domRestrictL (p : FPred) (r : FRel) : DomProof Γ (.dom (.restrict p r)) (.and p (.dom r))
    | domRestrictR (p : FPred) (r : FRel) : DomProof Γ (.and p (.dom r)) (.dom (.restrict p r))
    | domReidxIL (m : IMor) (r : FRel) : DomProof Γ (.dom (.reidxI m r)) (.reidxI m (.dom r))
    | domReidxIR (m : IMor) (r : FRel) : DomProof Γ (.reidxI m (.dom r)) (.dom (.reidxI m r))
    | domReidxXL (m : IMor) (r : FRel) : DomProof Γ (.dom (.reidxX m r)) (.reidxX m (.dom r))
    | domReidxXR (m : IMor) (r : FRel) : DomProof Γ (.reidxX m (.dom r)) (.dom (.reidxX m r))
    | domCompL (r s : FRel) : DomProof Γ (.dom (.fcomp r s)) (.dia r (.dom s))
    | domCompR (r s : FRel) : DomProof Γ (.dia r (.dom s)) (.dom (.fcomp r s))
    | diaMono (r : FRel) {p q : FPred} : DomProof Γ p q → DomProof Γ (.dia r p) (.dia r q)
    | diaParam (u : IPred) (r : FRel) :
        DomProof Γ (.and (.param u) (.dom r)) (.dia r (.param u))
    | forallElim {u : IPred} {p : FPred} :
        IDomProof Γ u (.forallX p) → DomProof Γ (.param u) p
    | forallCounit (p : FPred) : DomProof Γ (.param (.forallX p)) p
    | forallInst (m : IMor) (p : FPred) : DomProof Γ (.param (.forallX p)) (.reidxX m p)
    | paramTop : DomProof Γ .top (.param .top)
    | paramZero : DomProof Γ .zeroI (.param .zero)
    | natParamInduct {u : IPred} {p : FPred} :
        DomProof Γ (.and .zeroX (.param u)) p →
        DomProof Γ (.and (.param u) p) (.reidxX .succ p) →
        DomProof Γ (.param u) p

  /-- Parameter predicate derivations (`U ≤ V` on `I = Nat`). -/
  inductive IDomProof (Γ : DomTheory) : IPred → IPred → Type where
    | refl (u : IPred) : IDomProof Γ u u
    | trans {u v w : IPred} : IDomProof Γ u v → IDomProof Γ v w → IDomProof Γ u w
    | forallIntro {u : IPred} {p : FPred} :
        DomProof Γ (.param u) p → IDomProof Γ u (.forallX p)
    | forallReidxI (m : IMor) (p : FPred) :
        IDomProof Γ (.forallX (.reidxI m p)) (.reidx m (.forallX p))
    | natInduct {u : IPred} :
        IDomProof Γ .zero u → IDomProof Γ u (.reidx .succ u) → IDomProof Γ .top u
end

/-! ## Conservative compilation of Layer II into Layer I (`RelProof`) -/

theorem memPeanoExh (Γ : DomTheory) :
    ⟨.nat, (.top .nat, .or .zero (.existsFst .predRel))⟩ ∈ Γ.compile :=
  List.mem_cons_self

theorem memPeanoGen (Γ : DomTheory) :
    ⟨.nat, (.top .nat, .ig (.top .nat) .predRel)⟩ ∈ Γ.compile :=
  List.mem_cons_of_mem _ List.mem_cons_self

theorem memCompiledAx {Γ : DomTheory} {r s : FRel} (h : (r, s) ∈ Γ) :
    ⟨evalTy, (r.compile, s.compile)⟩ ∈ Γ.compile := by
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨(r, s), h, rfl⟩

/-- Derived Frobenius helper in Layer I: `π₁* p ∧ q ≤ π₁* r ⟹ p ∧ ∃_{π₁} q ≤ r`. -/
def andExistsElimL1 {Γ : RelTheory} {A B : RType} {p r : RPred A} {q : RPred (.prod A B)}
    (d : RelProof Γ (.and (.pull (.fst A B) p) q) (.pull (.fst A B) r)) :
    RelProof Γ (.and p (.existsFst q)) r :=
  .trans (.andComm p (.existsFst q))
    (.implElim (.existsIntro
      (.trans (.implIntro (.trans (.andComm q (.pull (.fst A B) p)) d))
        (.pullImplL (.fst A B) p r))))

/-- Syntactic `MorEq` lemmas for compiling `diaParam`, `domCompL`, and `domCompR`. -/
def morEqFstPairFstK :
    MorEq (.comp (.fst .nat .nat) (.fst natProdTy .nat))
      (.comp (.fst .nat .nat) pairFstK) :=
  .symm (.fstPair (.comp (.fst .nat .nat) (.fst natProdTy .nat)) (.snd natProdTy .nat))

def morEqFstSwapYZ :
    MorEq (.comp (.fst natProdTy .nat) (.comp (.fst evalTy .nat) swapYZ))
      (.comp (.fst natProdTy .nat) (.fst evalTy .nat)) :=
  let pMN : RMor (.prod evalTy .nat) natProdTy := .comp (.fst natProdTy .nat) (.fst evalTy .nat)
  let pZ : RMor (.prod evalTy .nat) .nat := .snd evalTy .nat
  let pY : RMor (.prod evalTy .nat) .nat := .comp (.snd natProdTy .nat) (.fst evalTy .nat)
  .trans (.compCongr (.refl (.fst natProdTy .nat)) (.fstPair (.pair pMN pZ) pY))
    (.fstPair pMN pZ)

def morEqFcompLSwapYZ :
    MorEq (.comp fcompL swapYZ) (.fst evalTy .nat) :=
  let pMN : RMor (.prod evalTy .nat) natProdTy := .comp (.fst natProdTy .nat) (.fst evalTy .nat)
  let pZ : RMor (.prod evalTy .nat) .nat := .snd evalTy .nat
  let pY : RMor (.prod evalTy .nat) .nat := .comp (.snd natProdTy .nat) (.fst evalTy .nat)
  .trans (.pairComp (.comp (.fst natProdTy .nat) (.fst evalTy .nat)) (.snd evalTy .nat) swapYZ)
    (.trans (.pairCongr
        (.trans (.compAssoc (.fst natProdTy .nat) (.fst evalTy .nat) swapYZ) morEqFstSwapYZ)
        (.sndPair (.pair pMN pZ) pY))
      (.trans (.symm (.pairComp (.fst natProdTy .nat) (.snd natProdTy .nat) (.fst evalTy .nat)))
        (.trans (.compCongr (.pairEta natProdTy .nat) (.refl (.fst evalTy .nat)))
          (.compIdL (.fst evalTy .nat)))))

def morEqFcompRSwapYZ :
    MorEq (.comp fcompR swapYZ) (.prodL pairFstK) :=
  let pMN : RMor (.prod evalTy .nat) natProdTy := .comp (.fst natProdTy .nat) (.fst evalTy .nat)
  let pM : RMor (.prod evalTy .nat) .nat := .comp (.fst .nat .nat) pMN
  let pZ : RMor (.prod evalTy .nat) .nat := .snd evalTy .nat
  let pY : RMor (.prod evalTy .nat) .nat := .comp (.snd natProdTy .nat) (.fst evalTy .nat)
  let hSndFstSwap : MorEq (.comp (.snd natProdTy .nat) (.comp (.fst evalTy .nat) swapYZ)) pZ :=
    .trans (.compCongr (.refl (.snd natProdTy .nat)) (.fstPair (.pair pMN pZ) pY))
      (.sndPair pMN pZ)
  let hPairMY : MorEq (.comp pairFstK (.fst evalTy .nat)) (.pair pM pY) :=
    .trans (.pairComp (.comp (.fst .nat .nat) (.fst natProdTy .nat)) (.snd natProdTy .nat)
        (.fst evalTy .nat))
      (.pairCongr (.compAssoc (.fst .nat .nat) (.fst natProdTy .nat) (.fst evalTy .nat)) (.refl pY))
  let hLhs1 : MorEq
      (.comp (.pair (.comp (.fst .nat .nat) (.comp (.fst natProdTy .nat) (.fst evalTy .nat)))
        (.snd evalTy .nat)) swapYZ)
      (.pair pM pY) :=
    .trans (.pairComp (.comp (.fst .nat .nat) (.comp (.fst natProdTy .nat) (.fst evalTy .nat)))
        (.snd evalTy .nat) swapYZ)
      (.pairCongr
        (.trans (.compAssoc (.fst .nat .nat) (.comp (.fst natProdTy .nat) (.fst evalTy .nat)) swapYZ)
          (.compCongr (.refl (.fst .nat .nat))
            (.trans (.compAssoc (.fst natProdTy .nat) (.fst evalTy .nat) swapYZ) morEqFstSwapYZ)))
        (.sndPair (.pair pMN pZ) pY))
  .trans (.pairComp _ (.comp (.snd natProdTy .nat) (.fst evalTy .nat)) swapYZ)
    (.pairCongr (.trans hLhs1 (.symm hPairMY))
      (.trans (.compAssoc (.snd natProdTy .nat) (.fst evalTy .nat) swapYZ) hSndFstSwap))

def morEqSwapYZSwapYZ :
    MorEq (.comp swapYZ swapYZ) (.id (.prod evalTy .nat)) :=
  let pMN : RMor (.prod evalTy .nat) natProdTy := .comp (.fst natProdTy .nat) (.fst evalTy .nat)
  let pZ : RMor (.prod evalTy .nat) .nat := .snd evalTy .nat
  let pY : RMor (.prod evalTy .nat) .nat := .comp (.snd natProdTy .nat) (.fst evalTy .nat)
  let hSndFstSwap : MorEq (.comp (.snd natProdTy .nat) (.comp (.fst evalTy .nat) swapYZ)) pZ :=
    .trans (.compCongr (.refl (.snd natProdTy .nat)) (.fstPair (.pair pMN pZ) pY))
      (.sndPair pMN pZ)
  let hFst : MorEq (.comp (.pair pMN pZ) swapYZ) (.fst evalTy .nat) :=
    .trans (.pairComp pMN pZ swapYZ)
      (.trans (.pairCongr
          (.trans (.compAssoc (.fst natProdTy .nat) (.fst evalTy .nat) swapYZ) morEqFstSwapYZ)
          (.sndPair (.pair pMN pZ) pY))
        (.trans (.symm (.pairComp (.fst natProdTy .nat) (.snd natProdTy .nat) (.fst evalTy .nat)))
          (.trans (.compCongr (.pairEta natProdTy .nat) (.refl (.fst evalTy .nat)))
            (.compIdL (.fst evalTy .nat)))))
  .trans (.pairComp (.pair pMN pZ) pY swapYZ)
    (.trans (.pairCongr hFst
        (.trans (.compAssoc (.snd natProdTy .nat) (.fst evalTy .nat) swapYZ) hSndFstSwap))
      (.pairEta evalTy .nat))

/-- Helper: compile `dom (reidx m R) ≤ reidx m (dom R)` for any `m : natProdTy → natProdTy`. -/
def compileDomReidxL {Γ : RelTheory} (m : RMor natProdTy natProdTy) (r : RPred evalTy) :
    RelProof Γ (.existsFst (.pull (.prodL m) r)) (.pull m (.existsFst r)) :=
  .existsIntro
    (.trans (.pullMono (.prodL m) (.existsUnit r))
      (.trans (.pullCompL (.prodL m) (.fst natProdTy .nat) (.existsFst r))
        (.trans (.pullMorEq (.fstProdL m) (.existsFst r))
          (.pullCompR (.fst natProdTy .nat) m (.existsFst r)))))

/-- Helper: compile `domCompL : dom (fcomp r s) ≤ dia r (dom s)` in Layer I. -/
def compileDomCompL {Γ : RelTheory} (r s : RPred evalTy) :
    RelProof Γ
      (.existsFst (.existsFst (.and (.pull fcompL r) (.pull fcompR s))))
      (.existsFst (.and r (.pull pairFstK (.existsFst s)))) :=
  let inner : RPred (.prod evalTy .nat) := .and (.pull fcompL r) (.pull fcompR s)
  let target : RPred natProdTy := .existsFst (.and r (.pull pairFstK (.existsFst s)))
  let hToPair : RelProof Γ inner
      (.pull swapYZ (.and (.pull (.fst evalTy .nat) r) (.pull (.prodL pairFstK) s))) :=
    let h1 : RelProof Γ (.pull fcompL r) (.pull swapYZ (.pull (.fst evalTy .nat) r)) :=
      let hMor : MorEq fcompL (.comp (.fst evalTy .nat) swapYZ) :=
        .trans (.symm (.compIdR fcompL))
          (.trans (.compCongr (.refl fcompL) (.symm morEqSwapYZSwapYZ))
            (.trans (.symm (.compAssoc fcompL swapYZ swapYZ))
              (.compCongr morEqFcompLSwapYZ (.refl swapYZ))))
      .trans (.pullMorEq hMor r) (.pullCompR swapYZ (.fst evalTy .nat) r)
    let h2 : RelProof Γ (.pull fcompR s) (.pull swapYZ (.pull (.prodL pairFstK) s)) :=
      let hMor : MorEq fcompR (.comp (.prodL pairFstK) swapYZ) :=
        .trans (.symm (.compIdR fcompR))
          (.trans (.compCongr (.refl fcompR) (.symm morEqSwapYZSwapYZ))
            (.trans (.symm (.compAssoc fcompR swapYZ swapYZ))
              (.compCongr morEqFcompRSwapYZ (.refl swapYZ))))
      .trans (.pullMorEq hMor s) (.pullCompR swapYZ (.prodL pairFstK) s)
    .trans (.andMono h1 h2) (.pullAndL swapYZ _ _)
  let hRightS : RelProof Γ (.pull (.prodL pairFstK) s)
      (.pull (.fst evalTy .nat) (.pull pairFstK (.existsFst s))) :=
    .trans (.pullMono (.prodL pairFstK) (.existsUnit s))
      (.trans (.pullCompL (.prodL pairFstK) (.fst natProdTy .nat) (.existsFst s))
        (.trans (.pullMorEq (.fstProdL pairFstK) (.existsFst s))
          (.pullCompR (.fst evalTy .nat) pairFstK (.existsFst s))))
  let hBody : RelProof Γ (.and (.pull (.fst evalTy .nat) r) (.pull (.prodL pairFstK) s))
      (.pull (.fst evalTy .nat) (.pull (.fst natProdTy .nat) target)) :=
    .trans (.andMono (.refl _) hRightS)
      (.trans (.pullAndL (.fst evalTy .nat) r (.pull pairFstK (.existsFst s)))
        (.pullMono (.fst evalTy .nat) (.existsUnit (.and r (.pull pairFstK (.existsFst s))))))
  let hPulled : RelProof Γ inner (.pull (.fst evalTy .nat) (.pull (.fst natProdTy .nat) target)) :=
    .trans hToPair
      (.trans (.pullMono swapYZ hBody)
        (.trans (.pullCompL swapYZ (.fst evalTy .nat) (.pull (.fst natProdTy .nat) target))
          (.trans (.pullCompL (.comp (.fst evalTy .nat) swapYZ) (.fst natProdTy .nat) target)
            (.trans (.pullMorEq morEqFstSwapYZ target)
              (.pullCompR (.fst evalTy .nat) (.fst natProdTy .nat) target)))))
  .existsIntro (.existsIntro hPulled)

/-- Helper: compile `domCompR : dia r (dom s) ≤ dom (fcomp r s)` in Layer I. -/
def compileDomCompR {Γ : RelTheory} (r s : RPred evalTy) :
    RelProof Γ
      (.existsFst (.and r (.pull pairFstK (.existsFst s))))
      (.existsFst (.existsFst (.and (.pull fcompL r) (.pull fcompR s)))) :=
  let compPred : RPred evalTy := .existsFst (.and (.pull fcompL r) (.pull fcompR s))
  let target : RPred natProdTy := .existsFst compPred
  let hInner : RelProof Γ (.and (.pull (.fst evalTy .nat) r) (.pull (.prodL pairFstK) s))
      (.pull (.fst evalTy .nat) (.pull (.fst natProdTy .nat) target)) :=
    let h1 : RelProof Γ (.pull (.fst evalTy .nat) r) (.pull swapYZ (.pull fcompL r)) :=
      .trans (.pullMorEq (.symm morEqFcompLSwapYZ) r) (.pullCompR swapYZ fcompL r)
    let h2 : RelProof Γ (.pull (.prodL pairFstK) s) (.pull swapYZ (.pull fcompR s)) :=
      .trans (.pullMorEq (.symm morEqFcompRSwapYZ) s) (.pullCompR swapYZ fcompR s)
    .trans (.andMono h1 h2)
      (.trans (.pullAndL swapYZ (.pull fcompL r) (.pull fcompR s))
        (.trans (.pullMono swapYZ (.existsUnit (.and (.pull fcompL r) (.pull fcompR s))))
          (.trans (.pullMono swapYZ (.pullMono (.fst evalTy .nat) (.existsUnit compPred)))
            (.trans (.pullCompL swapYZ (.fst evalTy .nat) (.pull (.fst natProdTy .nat) target))
              (.trans (.pullCompL (.comp (.fst evalTy .nat) swapYZ) (.fst natProdTy .nat) target)
                (.trans (.pullMorEq morEqFstSwapYZ target)
                  (.pullCompR (.fst evalTy .nat) (.fst natProdTy .nat) target)))))))
  .existsIntro
    (.trans (.andMono (.refl r) (.beckChevalleyExists pairFstK s))
      (andExistsElimL1 hInner))

/-- Helper: compile `natParamInduct` in Layer I via `RelProof.natProdSndInduct` + `impl`. -/
def compileNatParamInduct {Γ : DomTheory} {u : IPred} {p : FPred}
    (dBase : RelProof Γ.compile (.and (.pull (.snd .nat .nat) .zero) (.pull (.fst .nat .nat) u.compile))
      p.compile)
    (dStep : RelProof Γ.compile (.and (.pull (.fst .nat .nat) u.compile) p.compile)
      (.pull (.prodR .succ) p.compile)) :
    RelProof Γ.compile (.pull (.fst .nat .nat) u.compile) p.compile :=
  let up := RPred.pull (.fst .nat .nat) u.compile
  let w := RPred.impl up p.compile
  let hBaseW : RelProof Γ.compile (.pull (.snd .nat .nat) .zero) w := .implIntro dBase
  let hWU : RelProof Γ.compile (.and w up) (.and up p.compile) :=
    .andIntro (.andElimR w up) (.mp up p.compile)
  let hStepU : RelProof Γ.compile (.pull (.prodR .succ) up) up :=
    .trans (.pullCompL (.prodR .succ) (.fst .nat .nat) u.compile)
      (.pullMorEq (.fstProdR .succ) u.compile)
  let hStepW : RelProof Γ.compile w (.pull (.prodR .succ) w) :=
    .trans (.implIntro (.trans hWU dStep))
      (.trans (.implAntiL hStepU) (.pullImplL (.prodR .succ) up p.compile))
  let hTopW : RelProof Γ.compile (.top natProdTy) w :=
    RelProof.natProdSndInduct (.ax (memPeanoExh Γ)) (.ax (memPeanoGen Γ)) hBaseW hStepW
  .trans (.andIntro (.topIntro up) (.refl up)) (.implElim hTopW)

mutual
  /-- **Conservative Compilation (`FRelProof → RelProof`):**
  every Layer-II relation derivation compiles directly to a Layer-I `RelProof`. -/
  def FRelProof.compile {Γ : DomTheory} {r s : FRel} :
      FRelProof Γ r s → RelProof Γ.compile r.compile s.compile
    | .ax h => .ax (memCompiledAx h)
    | .refl r => .refl r.compile
    | .trans d₁ d₂ => .trans d₁.compile d₂.compile

  /-- **Conservative Compilation (`DomProof → RelProof`):**
  every Layer-II fibered predicate derivation compiles directly to a Layer-I `RelProof`. -/
  def DomProof.compile {Γ : DomTheory} {p q : FPred} :
      DomProof Γ p q → RelProof Γ.compile p.compile q.compile
    | .refl p => .refl p.compile
    | .trans d₁ d₂ => .trans d₁.compile d₂.compile
    | .topIntro p => .topIntro p.compile
    | .andIntro d₁ d₂ => .andIntro d₁.compile d₂.compile
    | .andElimL p q => .andElimL p.compile q.compile
    | .andElimR p q => .andElimR p.compile q.compile
    | .andMono d₁ d₂ => .andMono d₁.compile d₂.compile
    | .domMono d => .existsMono d.compile
    | .domGraph m => .graphTotal (.comp m.compile (.snd .nat .nat))
    | .domRestrictL p r =>
      .existsIntro
        (.trans (.andIntro (.andElimL _ _) (.trans (.andElimR _ _) (.existsUnit r.compile)))
          (.pullAndL (.fst natProdTy .nat) p.compile (.existsFst r.compile)))
    | .domRestrictR p r =>
      andExistsElimL1 (.existsUnit (.and (.pull (.fst natProdTy .nat) p.compile) r.compile))
    | .domReidxIL m r => compileDomReidxL (.prodL m.compile) r.compile
    | .domReidxIR m r => .beckChevalleyExists (.prodL m.compile) r.compile
    | .domReidxXL m r => compileDomReidxL (.prodR m.compile) r.compile
    | .domReidxXR m r => .beckChevalleyExists (.prodR m.compile) r.compile
    | .domCompL r s => compileDomCompL r.compile s.compile
    | .domCompR r s => compileDomCompR r.compile s.compile
    | .diaMono r d => .existsMono (.andMono (.refl r.compile) (.pullMono pairFstK d.compile))
    | .diaParam u r =>
      let hShift : RelProof Γ.compile
          (.pull (.fst natProdTy .nat) (.pull (.fst .nat .nat) u.compile))
          (.pull pairFstK (.pull (.fst .nat .nat) u.compile)) :=
        .trans (.pullCompL (.fst natProdTy .nat) (.fst .nat .nat) u.compile)
          (.trans (.pullMorEq morEqFstPairFstK u.compile)
            (.pullCompR pairFstK (.fst .nat .nat) u.compile))
      andExistsElimL1
        (.trans (.andIntro (.andElimR _ _) (.trans (.andElimL _ _) hShift))
          (.existsUnit (.and r.compile (.pull pairFstK (.pull (.fst .nat .nat) u.compile)))))
    | .forallElim d => .forallElim d.compile
    | .forallCounit p => .forallCounit p.compile
    | .forallInst m p =>
      .trans (.pullMorEq (.symm (.fstProdR m.compile)) (.forallFst p.compile))
        (.trans (.pullCompR (.prodR m.compile) (.fst .nat .nat) (.forallFst p.compile))
          (.pullMono (.prodR m.compile) (.forallCounit p.compile)))
    | .paramTop => .pullTopR (.fst .nat .nat)
    | .paramZero => .refl (.pull (.fst .nat .nat) .zero)
    | .natParamInduct d₁ d₂ => compileNatParamInduct d₁.compile d₂.compile

  /-- **Conservative Compilation (`IDomProof → RelProof`):**
  every Layer-II parameter predicate derivation compiles directly to a Layer-I `RelProof`. -/
  def IDomProof.compile {Γ : DomTheory} {u v : IPred} :
      IDomProof Γ u v → RelProof Γ.compile u.compile v.compile
    | .refl u => .refl u.compile
    | .trans d₁ d₂ => .trans d₁.compile d₂.compile
    | .forallIntro d => .forallIntro d.compile
    | .forallReidxI m p => .beckChevalleyForall m.compile p.compile
    | .natInduct d₁ d₂ =>
      RelProof.natInduct (.ax (memPeanoExh Γ)) (.ax (memPeanoGen Γ)) d₁.compile d₂.compile
end

/-- **Immediate Soundness of Layer II in `Completion`:**
a 1-line corollary of conservative compilation (`DomProof.compile`) and `RelProof.sound`. -/
theorem DomProof.sound {Γ : DomTheory} {env : RelEnv}
    (hΓ : RelModels env Γ.compile) {p q : FPred} (d : DomProof Γ p q) :
    p.compile.sem env ≤ q.compile.sem env :=
  d.compile.sound hΓ

/-! ## Layer-II kernel-reducible metrics: steps, predicate width, full subterm width, and rarity -/

/-- Tagged union of all Layer-II syntactic objects for deduplicated subterm & rarity metrics. -/
inductive DTerm where
  | imor (m : IMor)
  | ipred (u : IPred)
  | fpred (p : FPred)
  | frel (r : FRel)
  deriving DecidableEq, Repr

def DTerm.bits : DTerm → ℕ
  | .imor m => m.bits
  | .ipred u => u.bits
  | .fpred p => p.bits
  | .frel r => r.bits

def insertU {α : Type} [DecidableEq α] (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if x = y then y :: ys else y :: insertU x ys

def mergeU {α : Type} [DecidableEq α] : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => insertU x (mergeU xs ys)

mutual
  def IPred.subterms : IPred → List DTerm
    | u@.top | u@.zero => [.ipred u]
    | u@(.reidx m v) => insertU (.ipred u) (insertU (.imor m) v.subterms)
    | u@(.forallX p) => insertU (.ipred u) p.subterms

  def FPred.subterms : FPred → List DTerm
    | p@.top | p@.zeroI | p@.zeroX => [.fpred p]
    | p@(.param u) => insertU (.fpred p) u.subterms
    | p@(.and a b) => insertU (.fpred p) (mergeU a.subterms b.subterms)
    | p@(.reidxI m q) | p@(.reidxX m q) => insertU (.fpred p) (insertU (.imor m) q.subterms)
    | p@(.dom r) => insertU (.fpred p) r.subterms
    | p@(.dia r q) => insertU (.fpred p) (mergeU r.subterms q.subterms)

  def FRel.subterms : FRel → List DTerm
    | r@(.atom _) => [.frel r]
    | r@(.graphX m) => insertU (.frel r) [.imor m]
    | r@(.restrict p s) => insertU (.frel r) (mergeU p.subterms s.subterms)
    | r@(.reidxI m s) | r@(.reidxX m s) => insertU (.frel r) (insertU (.imor m) s.subterms)
    | r@(.fcomp a b) => insertU (.frel r) (mergeU a.subterms b.subterms)
end

mutual
  def FRelProof.steps {Γ : DomTheory} {r s : FRel} : FRelProof Γ r s → ℕ
    | .ax _ | .refl _ => 1
    | .trans d₁ d₂ => 1 + d₁.steps + d₂.steps

  def DomProof.steps {Γ : DomTheory} {p q : FPred} : DomProof Γ p q → ℕ
    | .refl _ | .topIntro _ | .andElimL _ _ | .andElimR _ _ | .domGraph _
    | .domRestrictL _ _ | .domRestrictR _ _ | .domReidxIL _ _ | .domReidxIR _ _
    | .domReidxXL _ _ | .domReidxXR _ _ | .domCompL _ _ | .domCompR _ _
    | .diaParam _ _ | .forallCounit _ | .forallInst _ _ | .paramTop | .paramZero => 1
    | .domMono d => 1 + d.steps
    | .diaMono _ d => 1 + d.steps
    | .forallElim d => 1 + d.steps
    | .trans d₁ d₂ | .andIntro d₁ d₂ | .andMono d₁ d₂ | .natParamInduct d₁ d₂ =>
      1 + d₁.steps + d₂.steps

  def IDomProof.steps {Γ : DomTheory} {u v : IPred} : IDomProof Γ u v → ℕ
    | .refl _ | .forallReidxI _ _ => 1
    | .forallIntro d => 1 + d.steps
    | .trans d₁ d₂ | .natInduct d₁ d₂ => 1 + d₁.steps + d₂.steps
end

mutual
  /-- Deduplicated judgment-endpoint terms in an `FRelProof`. -/
  def FRelProof.endpoints {Γ : DomTheory} {r s : FRel} : FRelProof Γ r s → List DTerm
    | .ax _ | .refl _ => insertU (.frel r) [.frel s]
    | .trans d₁ d₂ => insertU (.frel r) (insertU (.frel s) (mergeU d₁.endpoints d₂.endpoints))

  /-- Deduplicated judgment-endpoint terms in a `DomProof`. -/
  def DomProof.endpoints {Γ : DomTheory} {p q : FPred} : DomProof Γ p q → List DTerm
    | .refl _ | .topIntro _ | .andElimL _ _ | .andElimR _ _ | .domGraph _
    | .domRestrictL _ _ | .domRestrictR _ _ | .domReidxIL _ _ | .domReidxIR _ _
    | .domReidxXL _ _ | .domReidxXR _ _ | .domCompL _ _ | .domCompR _ _
    | .diaParam _ _ | .forallCounit _ | .forallInst _ _ | .paramTop | .paramZero =>
      insertU (.fpred p) [.fpred q]
    | .domMono d => insertU (.fpred p) (insertU (.fpred q) d.endpoints)
    | .diaMono _ d => insertU (.fpred p) (insertU (.fpred q) d.endpoints)
    | .forallElim d => insertU (.fpred p) (insertU (.fpred q) d.endpoints)
    | .trans d₁ d₂ | .andIntro d₁ d₂ | .andMono d₁ d₂ | .natParamInduct d₁ d₂ =>
      insertU (.fpred p) (insertU (.fpred q) (mergeU d₁.endpoints d₂.endpoints))

  /-- Deduplicated judgment-endpoint terms in an `IDomProof`. -/
  def IDomProof.endpoints {Γ : DomTheory} {u v : IPred} : IDomProof Γ u v → List DTerm
    | .refl _ | .forallReidxI _ _ => insertU (.ipred u) [.ipred v]
    | .forallIntro d => insertU (.ipred u) (insertU (.ipred v) d.endpoints)
    | .trans d₁ d₂ | .natInduct d₁ d₂ =>
      insertU (.ipred u) (insertU (.ipred v) (mergeU d₁.endpoints d₂.endpoints))
end

def DTerm.subterms : DTerm → List DTerm
  | .imor m => [.imor m]
  | .ipred u => u.subterms
  | .fpred p => p.subterms
  | .frel r => r.subterms

/-- All distinct subterms (predicates, relations, parameter predicates, morphisms) in a proof. -/
def DomProof.allSubterms {Γ : DomTheory} {p q : FPred} (d : DomProof Γ p q) : List DTerm :=
  d.endpoints.foldl (fun acc t => mergeU t.subterms acc) []

/-- Endpoint predicate/relation width of a Layer-II derivation. -/
def DomProof.predWidth {Γ : DomTheory} {p q : FPred} (d : DomProof Γ p q) : ℕ :=
  d.endpoints.length

/-- Full subterm width of a Layer-II derivation. -/
def DomProof.termWidth {Γ : DomTheory} {p q : FPred} (d : DomProof Γ p q) : ℕ :=
  d.allSubterms.length

/-- Rarity / max description length `B(π) = max_{e ∈ subterms(π)} bits(e)`. -/
def DomProof.maxBits {Γ : DomTheory} {p q : FPred} (d : DomProof Γ p q) : ℕ :=
  d.allSubterms.foldl (fun acc t => max acc t.bits) 0

/-- Initial theory subterms `D₀` (subterms of the ground axioms in `Γ`). -/
def DomTheory.subterms (Γ : DomTheory) : List DTerm :=
  Γ.foldl (fun acc e => mergeU (mergeU e.1.subterms e.2.subterms) acc) []

/-- Additional subterms `E_{D₀}(π)` required beyond the ground theory `Γ`. -/
def DomProof.extraSubterms {Γ : DomTheory} {p q : FPred} (d : DomProof Γ p q) : List DTerm :=
  let base := Γ.subterms
  d.allSubterms.filter fun t => !(base.contains t)

/-- Additional term width `W_{D₀}(π) = |E_{D₀}(π)|`. -/
def DomProof.extraWidth {Γ : DomTheory} {p q : FPred} (d : DomProof Γ p q) : ℕ :=
  d.extraSubterms.length

/-- Additional rarity `B_{D₀}(π) = max_{e ∈ E_{D₀}(π)} bits(e)`. -/
def DomProof.extraMaxBits {Γ : DomTheory} {p q : FPred} (d : DomProof Γ p q) : ℕ :=
  d.extraSubterms.foldl (fun acc t => max acc t.bits) 0

end Hstar.Observation.Completion.DomainAlg
