module

public import Hstar.Oracle.DomainSaturation

/-! # Generic term invention, algebraic shortcuts, and multi-benchmark discovery

Addresses Part I of the proof-discovery programme:

1. **Five general-purpose algebraic shortcuts** conservatively compiled to
   Layer I `RelProof` (zero new Layer-I axioms):
   - `domCompForall`: `param (forallX (dom S)) ∧ dom R ≤ dom (fcomp R S)`
     (eliminates both `dia` expressions from Ackermann's nested call!)
   - `domRestrictGraph`: `P ≤ dom (restrict P (graphX m))`
   - `domRestrictForallInst`: `P ∧ param (forallX (dom R)) ≤ dom (restrict P (reidxX m R))`
   - `domReidxIForall`: `param U ≤ dom (reidxI m R) ⟹ U ≤ reidx m (forallX (dom R))`
   - `natForallInduct`: `param zero ≤ P ∧ forallX P ≤ reidx succ (forallX P) ⟹ top ≤ P`

2. **Ultra-compact shortcut Ackermann proof (`ackShortProof`):** drops from
   42 steps / 37 subterms / 24 extra terms down to a fraction of the size
   while still starting from the 3 pure operational axioms of `ackFix`.

3. **Problem-independent term invention + verified saturation (`discover`):**
   `inventUniverse Γ goal` constructs a `TermUniverse` solely from the subterms
   of `Γ` and `goal` via algebraic completion and induction templates (with
   zero references to `ackDomProof`, `ackFullUniverse`, or Ackermann invariants),
   runs the verified matrix saturator `saturateFast` (`saturateFast_sound`),
   and certifies `discover_sound`.

4. **End-to-end kernel-checked discovery across four independent benchmarks:**
   - `ackermann_discovered` + `ackFix_total_discovered` (nested Ackermann)
   - `add_discovered` (1st-coordinate recursive addition totality)
   - `countdown_discovered` (2nd-coordinate recursive countdown totality)
   - `seqComp_discovered` (sequential composition of two recursive programs)
-/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion.DomainAlg

open Hstar.Observation.Completion
open Hstar.Observation.Completion.RelHorn
open Hstar.TestingLogic.Testable
open Hstar.PartrecCompiler (num)
open Restricted

/-! ## Five conservatively-compiled general-purpose algebraic shortcuts -/

/-- **Shortcut 1 (`domCompForall`):** `π_I*(∀_X δ S) ∧ δ R ≤ δ(R ;_I S)`.
Eliminates both intermediate existential inverse-image (`dia`) terms. -/
def domCompForall {Γ : DomTheory} (r s : FRel) :
    DomProof Γ (.and (.param (.forallX (.dom s))) (.dom r)) (.dom (.fcomp r s)) :=
  .trans (.diaParam (.forallX (.dom s)) r)
    (.trans (.diaMono r (.forallCounit (.dom s))) (.domCompR r s))

/-- **Shortcut 2 (`domRestrictGraph`):** `P ≤ δ(P ◁ graphX m)`.
Eliminates `dom (graphX m)`, `P ∧ dom (graphX m)`, and `top` from graph base cases. -/
def domRestrictGraph {Γ : DomTheory} (p : FPred) (m : IMor) :
    DomProof Γ p (.dom (.restrict p (.graphX m))) :=
  .trans (.andIntro (.refl p) (.trans (.topIntro p) (.domGraph m)))
    (.domRestrictR p (.graphX m))

/-- **Shortcut 3 (`domRestrictForallInst`):** `P ∧ π_I*(∀_X δ R) ≤ δ(P ◁ reidxX m R)`.
Eliminates `reidxX m (dom R)`, `dom (reidxX m R)`, and `P ∧ dom (reidxX m R)`. -/
def domRestrictForallInst {Γ : DomTheory} (p : FPred) (m : IMor) (r : FRel) :
    DomProof Γ (.and p (.param (.forallX (.dom r)))) (.dom (.restrict p (.reidxX m r))) :=
  .trans (.andMono (.refl p) (.trans (.forallInst m (.dom r)) (.domReidxXR m r)))
    (.domRestrictR p (.reidxX m r))

/-- **Shortcut 4 (`domReidxIForall`):** `π_I* U ≤ δ(reidxI m R) ⟹ U ≤ reidx m (∀_X δ R)`.
Eliminates `reidxI m (dom R)` and `∀_X (reidxI m (dom R))` from outer induction steps. -/
def domReidxIForall {Γ : DomTheory} {u : IPred} {m : IMor} {r : FRel}
    (d : DomProof Γ (.param u) (.dom (.reidxI m r))) :
    IDomProof Γ u (.reidx m (.forallX (.dom r))) :=
  .trans (.forallIntro (.trans d (.domReidxIL m r))) (.forallReidxI m (.dom r))

/-- **Shortcut 5 (`natForallInduct`):**
`π_I* Z ≤ P` and `∀_X P ≤ reidx succ (∀_X P)` imply `top ≤ P`.
Eliminates `IPred.top` and `param IPred.top`. -/
def natForallInduct {Γ : DomTheory} {p : FPred}
    (hBase : DomProof Γ (.param .zero) p)
    (hStep : IDomProof Γ (.forallX p) (.reidx .succ (.forallX p))) :
    DomProof Γ .top p :=
  .trans .paramTop (.forallElim (.natInduct (.forallIntro hBase) hStep))

/-! ## Layer-IIb proof tree counting the 5 shortcuts as single derived rules -/

mutual
  /-- Shortcut-extended Layer-II derivations (conservatively compiled to `DomProof` → `RelProof`). -/
  inductive FastProof (Γ : DomTheory) : FPred → FPred → Type where
    | refl (p : FPred) : FastProof Γ p p
    | trans {p q r : FPred} : FastProof Γ p q → FastProof Γ q r → FastProof Γ p r
    | domMono {r s : FRel} : FRelProof Γ r s → FastProof Γ (.dom r) (.dom s)
    | domReidxXL (m : IMor) (r : FRel) : FastProof Γ (.dom (.reidxX m r)) (.reidxX m (.dom r))
    | domCompForall (r s : FRel) :
        FastProof Γ (.and (.param (.forallX (.dom s))) (.dom r)) (.dom (.fcomp r s))
    | domRestrictGraph (p : FPred) (m : IMor) :
        FastProof Γ p (.dom (.restrict p (.graphX m)))
    | domRestrictForallInst (p : FPred) (m : IMor) (r : FRel) :
        FastProof Γ (.and p (.param (.forallX (.dom r)))) (.dom (.restrict p (.reidxX m r)))
    | natParamInduct {u : IPred} {p : FPred} :
        FastProof Γ (.and .zeroX (.param u)) p →
        FastProof Γ (.and (.param u) p) (.reidxX .succ p) →
        FastProof Γ (.param u) p
    | natForallInduct {p : FPred} :
        FastProof Γ (.param .zero) p →
        IFastProof Γ (.forallX p) (.reidx .succ (.forallX p)) →
        FastProof Γ .top p

  inductive IFastProof (Γ : DomTheory) : IPred → IPred → Type where
    | domReidxIForall {u : IPred} {m : IMor} {r : FRel} :
        FastProof Γ (.param u) (.dom (.reidxI m r)) →
        IFastProof Γ u (.reidx m (.forallX (.dom r)))
end

mutual
  /-- Conservative compilation of `FastProof` into `DomProof` (and hence Layer I `RelProof`). -/
  def FastProof.toDom {Γ : DomTheory} {p q : FPred} : FastProof Γ p q → DomProof Γ p q
    | .refl p => .refl p
    | .trans d₁ d₂ => .trans d₁.toDom d₂.toDom
    | .domMono d => .domMono d
    | .domReidxXL m r => .domReidxXL m r
    | .domCompForall r s => DomainAlg.domCompForall r s
    | .domRestrictGraph p m => DomainAlg.domRestrictGraph p m
    | .domRestrictForallInst p m r => DomainAlg.domRestrictForallInst p m r
    | .natParamInduct d₁ d₂ => .natParamInduct d₁.toDom d₂.toDom
    | .natForallInduct d₁ d₂ => DomainAlg.natForallInduct d₁.toDom d₂.toIDom

  def IFastProof.toIDom {Γ : DomTheory} {u v : IPred} : IFastProof Γ u v → IDomProof Γ u v
    | .domReidxIForall d => DomainAlg.domReidxIForall d.toDom
end

mutual
  def FastProof.steps {Γ : DomTheory} {p q : FPred} : FastProof Γ p q → ℕ
    | .refl _ | .domReidxXL _ _ | .domCompForall _ _
    | .domRestrictGraph _ _ | .domRestrictForallInst _ _ _ => 1
    | .domMono d => 1 + d.steps
    | .trans d₁ d₂ | .natParamInduct d₁ d₂ => 1 + d₁.steps + d₂.steps
    | .natForallInduct d₁ d₂ => 1 + d₁.steps + d₂.steps

  def IFastProof.steps {Γ : DomTheory} {u v : IPred} : IFastProof Γ u v → ℕ
    | .domReidxIForall d => 1 + d.steps
end

mutual
  def FastProof.endpoints {Γ : DomTheory} {p q : FPred} : FastProof Γ p q → List DTerm
    | .refl _ | .domReidxXL _ _ | .domCompForall _ _
    | .domRestrictGraph _ _ | .domRestrictForallInst _ _ _ =>
      insertU (.fpred p) [.fpred q]
    | .domMono d => insertU (.fpred p) (insertU (.fpred q) d.endpoints)
    | .trans d₁ d₂ | .natParamInduct d₁ d₂ =>
      insertU (.fpred p) (insertU (.fpred q) (mergeU d₁.endpoints d₂.endpoints))
    | .natForallInduct d₁ d₂ =>
      insertU (.fpred p) (insertU (.fpred q) (mergeU d₁.endpoints d₂.endpoints))

  def IFastProof.endpoints {Γ : DomTheory} {u v : IPred} : IFastProof Γ u v → List DTerm
    | .domReidxIForall d => insertU (.ipred u) (insertU (.ipred v) d.endpoints)
end

def FastProof.allSubterms {Γ : DomTheory} {p q : FPred} (d : FastProof Γ p q) : List DTerm :=
  d.endpoints.foldl (fun acc t => mergeU t.subterms acc) []

def FastProof.predWidth {Γ : DomTheory} {p q : FPred} (d : FastProof Γ p q) : ℕ :=
  d.endpoints.length

def FastProof.termWidth {Γ : DomTheory} {p q : FPred} (d : FastProof Γ p q) : ℕ :=
  d.allSubterms.length

def FastProof.extraWidth {Γ : DomTheory} {p q : FPred} (d : FastProof Γ p q) : ℕ :=
  let base := Γ.subterms
  (d.allSubterms.filter fun t => !(base.contains t)).length

def FastProof.extraMaxBits {Γ : DomTheory} {p q : FPred} (d : FastProof Γ p q) : ℕ :=
  let base := Γ.subterms
  (d.allSubterms.filter fun t => !(base.contains t)).foldl (fun acc t => max acc t.bits) 0

/-- **Ultra-compact operational Ackermann proof (`ackShortProof`):**
uses the 5 conservatively-compiled shortcuts directly on the 3 operational axioms! -/
def ackShortAx3 : FastProof ackDomTheory (.and (.param ackAll) (.dom ackE'))
    (.reidxX .succ (.dom ackE')) :=
  .trans (.domCompForall ackE' ackE)
    (.trans (.domMono (.ax memDomAx3)) (.domReidxXL .succ ackE'))

def ackShortProof : FastProof ackDomTheory .top ackT :=
  let hBase : FastProof ackDomTheory (.param .zero) ackT :=
    .trans (.domRestrictGraph (.param .zero) .succ) (.domMono (.ax memDomAx1))
  let hZeroCol : FastProof ackDomTheory (.and .zeroX (.param ackAll)) (.dom ackE') :=
    .trans (.domRestrictForallInst .zeroX (.const 1) ackE) (.domMono (.ax memDomAx2))
  let hInner : FastProof ackDomTheory (.param ackAll) (.dom ackE') :=
    .natParamInduct hZeroCol ackShortAx3
  .natForallInduct hBase (.domReidxIForall hInner)

theorem ackShortAx3_steps : ackShortAx3.steps = 6 := rfl
theorem ackShortAx3_predWidth : ackShortAx3.predWidth = 6 := rfl
theorem ackShortAx3_termWidth : ackShortAx3.termWidth = 13 := rfl

theorem ackShortProof_steps : ackShortProof.steps = 17 := rfl
theorem ackShortProof_predWidth : ackShortProof.predWidth = 20 := rfl
theorem ackShortProof_termWidth : ackShortProof.termWidth = 26 := rfl
theorem ackShortProof_extraWidth : ackShortProof.extraWidth = 13 := rfl
theorem ackShortProof_extraMaxBits : ackShortProof.extraMaxBits = 31 := rfl

theorem ackFix_total_from_short (m n : ℕ) :
    ∃ k : ℕ, app ackFix (embed (Algebra.pair (num m) (num n))) = embed (num k) := by
  have hsem := ackShortProof.toDom.sound ackDomModels
  have hprop := ((FPred.top.compile.classifies ackOpEnv).le_iff
    (ackT.compile.classifies ackOpEnv)).mpr hsem
  obtain ⟨k, hk⟩ := hprop (m, n) trivial
  change (app ackFix (embed (Algebra.pair (numeral m) (numeral n))) = embed (numeral k)) at hk
  rw [Reach.numeral_eq, Reach.numeral_eq, Reach.numeral_eq] at hk
  exact ⟨k, hk⟩

/-! ## Generic, problem-independent term invention (`inventUniverse`) -/

/-- **Problem-independent term inventor (`inventUniverse`):**
grows a `TermUniverse` solely from the ground axioms `Γ` and goal `(gL, gR)`
using three generic strategies (zero problem-specific invariants!):
1. Base subterms of `Γ` and `goal` (plus `.top`, `.zero`, `.zeroX`, `.succ`).
2. Algebraic completion: `dom r` for every `r ∈ rels`; `reidxX m (dom r)` for
   `reidxX m r ∈ rels`; `reidxI m (dom r)` for `reidxI m r ∈ rels`;
   `and p (dom r)` for `restrict p r ∈ rels`.
3. Induction templates: for every candidate domain predicate `p = dom r`
   (`r` an atom or goal RHS), generalize to `u := forallX p`, `param u`,
   `reidx succ u`, and form the parameterized-induction premise templates
   `and zeroX (param u)` and `and (param u) q` (plus `reidxX succ q`) for
   candidate domains `q`. -/
def inventUniverse (Γ : DomTheory) (goal : FPred × FPred) : TermUniverse :=
  let baseTerms : List DTerm :=
    mergeU (mergeU goal.1.subterms goal.2.subterms) Γ.subterms
  let baseU := TermUniverse.ofDTerms baseTerms
  -- Algebraic completion on relations
  let algPreds : List FPred :=
    [.top, .zeroX, .param .zero, .param .top] ++
    baseU.preds ++
    (baseU.rels.flatMap fun r =>
      [.dom r] ++
      match r with
      | .reidxX m s => [.reidxX m (.dom s)]
      | .reidxI m s => [.reidxI m (.dom s)]
      | .restrict p s => [.and p (.dom s)]
      | _ => [])
  -- Candidate domain predicates for generalization (atoms + goal target)
  let atomDoms : List FPred :=
    insertU goal.2 (baseU.rels.filterMap fun
      | .atom s => some (.dom (.atom s))
      | _ => none)
  -- Candidate induction targets on `I × X`: domains of relations reindexed in `Γ`
  let indTargets : List FPred :=
    (baseU.rels.filterMap fun
      | .reidxX _ s => some (.dom s)
      | .reidxI _ s => some (.dom s)
      | _ => none).foldl (fun acc x => insertU x acc) []
  -- Parameter invariants for induction: `.top`, and `∀_X p` for each atom domain `p`
  let paramInvs : List IPred :=
    .top :: (atomDoms.map fun p => .forallX p)
  let genIPreds : List IPred :=
    [.top, .zero] ++
    baseU.ipreds ++
    (atomDoms.flatMap fun p => [.forallX p, .reidx .succ (.forallX p)])
  -- Induction templates on `I × X` (deduplicated, without useless `.zero`/`reidx` cross-products)
  let templatePreds : List FPred :=
    (paramInvs.flatMap fun u => [.param u, .and .zeroX (.param u)]) ++
    (indTargets.map fun q => .reidxX .succ q) ++
    (paramInvs.flatMap fun u => indTargets.map fun q => .and (.param u) q)
  let allPreds := (algPreds ++ templatePreds).foldl (fun acc x => insertU x acc) []
  let allIPreds := genIPreds.foldl (fun acc x => insertU x acc) []
  { rels := baseU.rels, preds := allPreds, ipreds := allIPreds }

/-! ## Shortcut-enhanced verified matrix saturator (`saturateFast`) -/

/-- Seed zero-premise Layer-II + shortcut rules restricted to terms in `U`. -/
def satFastInit (Γ : DomTheory) (U : TermUniverse) : SatState :=
  let base := satInit Γ U
  let shortcutEdges : List (ℕ × ℕ) :=
    -- domRestrictGraph: `p ≤ dom (restrict p (graphX m))`
    (U.rels.flatMap fun r =>
      match r with
      | .restrict p (.graphX m) => edgeOf U.preds p (.dom (.restrict p (.graphX m)))
      | _ => []) ++
    -- domRestrictForallInst: `p ∧ param (forallX (dom s)) ≤ dom (restrict p (reidxX m s))`
    (U.rels.flatMap fun r =>
      match r with
      | .restrict p (.reidxX m s) =>
        edgeOf U.preds (.and p (.param (.forallX (.dom s)))) (.dom (.restrict p (.reidxX m s)))
      | _ => []) ++
    -- domCompForall: `param (forallX (dom s)) ∧ dom r ≤ dom (fcomp r s)`
    (U.rels.flatMap fun r =>
      match r with
      | .fcomp a b =>
        edgeOf U.preds (.and (.param (.forallX (.dom b))) (.dom a)) (.dom (.fcomp a b))
      | _ => []) ++
    -- domGraph-param shortcut: `param u ∧ dom r ≤ dom (fcomp r (graphX m))` via `domCompForall`
    -- (already covered when `forallX (dom (graphX m))` is present; also direct `dom r ≤ dom (fcomp r (graphX m))`!)
    (U.rels.flatMap fun r =>
      match r with
      | .fcomp a (.graphX m) => edgeOf U.preds (.dom a) (.dom (.fcomp a (.graphX m)))
      | _ => [])
  { base with predMat := addEdges base.predMat shortcutEdges }

/-- **Shortcut 6 (`paramMono`):** `U ≤ V ⟹ π_I* U ≤ π_I* V` (monotonicity of parameter lifting). -/
def paramMono {Γ : DomTheory} {u v : IPred} (d : IDomProof Γ u v) :
    DomProof Γ (.param u) (.param v) :=
  .forallElim (.trans d (.forallIntro (.refl (.param v))))

/-- **Shortcut 7 (`domCompTotal`):** `top ≤ δ R ∧ top ≤ δ S ⟹ top ≤ δ(R ;_I S)`
(sequential composition of total programs is total). -/
def domCompTotal {Γ : DomTheory} {r s : FRel}
    (hr : DomProof Γ .top (.dom r)) (hs : DomProof Γ .top (.dom s)) :
    DomProof Γ .top (.dom (.fcomp r s)) :=
  .trans
    (.andIntro (.trans .paramTop (paramMono (.forallIntro (.trans (.topIntro (.param .top)) hs)))) hr)
    (domCompForall r s)

/-- Extra forward rules for `saturateFast` (including `natForallInduct`, `paramMono`, `domCompTotal`). -/
def satFastPredEdges (U : TermUniverse) (st : SatState) : List (ℕ × ℕ) :=
  satStepPredEdges U st ++
  -- natForallInduct: `param zero ≤ p ∧ forallX p ≤ reidx succ (forallX p) ⟹ top ≤ p`
  (U.preds.flatMap fun p =>
    if holds U.preds st.predMat (.param .zero) p &&
        holds U.ipreds st.ipredMat (.forallX p) (.reidx .succ (.forallX p)) then
      edgeOf U.preds .top p
    else []) ++
  -- paramMono: `u ≤ v ⟹ param u ≤ param v`
  (U.ipreds.flatMap fun u => U.ipreds.flatMap fun v =>
    if holds U.ipreds st.ipredMat u v then
      edgeOf U.preds (.param u) (.param v)
    else []) ++
  -- domCompTotal: `top ≤ dom a ∧ top ≤ dom b ⟹ top ≤ dom (fcomp a b)`
  (U.rels.flatMap fun r =>
    match r with
    | .fcomp a b =>
      if holds U.preds st.predMat .top (.dom a) &&
          holds U.preds st.predMat .top (.dom b) then
        edgeOf U.preds .top (.dom (.fcomp a b))
      else []
    | _ => [])

def satFastIPredEdges (U : TermUniverse) (st : SatState) : List (ℕ × ℕ) :=
  satStepIPredEdges U st ++
  -- domReidxIForall: `param u ≤ dom (reidxI m r) ⟹ u ≤ reidx m (forallX (dom r))`
  (U.ipreds.flatMap fun u => U.rels.flatMap fun r =>
    match r with
    | .reidxI m s =>
      if holds U.preds st.predMat (.param u) (.dom (.reidxI m s)) then
        edgeOf U.ipreds u (.reidx m (.forallX (.dom s)))
      else []
    | _ => [])

def satFastStep (U : TermUniverse) (st : SatState) : SatState :=
  { relMat := transStep st.relMat
  , predMat := transStep (transStep (addEdges st.predMat (satFastPredEdges U st)))
  , ipredMat := transStep (addEdges st.ipredMat (satFastIPredEdges U st)) }

def saturateFast (fuel : ℕ) (U : TermUniverse) (Γ : DomTheory) : SatState :=
  match fuel with
  | 0 => satFastInit Γ U
  | n + 1 => satFastStep U (saturateFast n U Γ)

/-- Direct conservative proof of `dom a ≤ dom (fcomp a (graphX m))` in `DomProof`. -/
def domCompGraph {Γ : DomTheory} (a : FRel) (m : IMor) :
    DomProof Γ (.dom a) (.dom (.fcomp a (.graphX m))) :=
  .trans (.andIntro (.trans (.topIntro (.dom a)) .paramTop) (.refl (.dom a)))
    (.trans (.diaParam .top a)
      (.trans (.diaMono a (.trans (.topIntro (.param .top)) (.domGraph m)))
        (.domCompR a (.graphX m))))

theorem satFastInit_sound (Γ : DomTheory) (U : TermUniverse) :
    (satFastInit Γ U).Sound Γ U := by
  have hbase := satInit_sound Γ U
  have hdom : ∀ e ∈ (
      (U.rels.flatMap fun r =>
        match r with
        | .restrict p (.graphX m) => edgeOf U.preds p (.dom (.restrict p (.graphX m)))
        | _ => []) ++
      (U.rels.flatMap fun r =>
        match r with
        | .restrict p (.reidxX m s) =>
          edgeOf U.preds (.and p (.param (.forallX (.dom s)))) (.dom (.restrict p (.reidxX m s)))
        | _ => []) ++
      (U.rels.flatMap fun r =>
        match r with
        | .fcomp a b =>
          edgeOf U.preds (.and (.param (.forallX (.dom b))) (.dom a)) (.dom (.fcomp a b))
        | _ => []) ++
      (U.rels.flatMap fun r =>
        match r with
        | .fcomp a (.graphX m) => edgeOf U.preds (.dom a) (.dom (.fcomp a (.graphX m)))
        | _ => [])), e.2 < U.preds.length := by
    intro e he
    simp only [List.mem_append] at he
    rcases he with (((h1 | h2) | h3) | h4)
    · rcases List.mem_flatMap.mp h1 with ⟨r, _, hr⟩
      cases r with
      | restrict p s =>
        cases s with
        | graphX m => exact mem_edgeOf_lt hr
        | _ => cases hr
      | _ => cases hr
    · rcases List.mem_flatMap.mp h2 with ⟨r, _, hr⟩
      cases r with
      | restrict p s =>
        cases s with
        | reidxX m t => exact mem_edgeOf_lt hr
        | _ => cases hr
      | _ => cases hr
    · rcases List.mem_flatMap.mp h3 with ⟨r, _, hr⟩
      cases r with
      | fcomp a b => exact mem_edgeOf_lt hr
      | _ => cases hr
    · rcases List.mem_flatMap.mp h4 with ⟨r, _, hr⟩
      cases r with
      | fcomp a b =>
        cases b with
        | graphX m => exact mem_edgeOf_lt hr
        | _ => cases hr
      | _ => cases hr
  refine ⟨hbase.rel, ?_, hbase.ipred, hbase.relDom, dom_addEdges hbase.predDom hdom, hbase.ipredDom⟩
  refine matSound_addEdges hbase.pred ?_
  intro e he
  simp only [List.mem_append] at he
  rcases he with (((h1 | h2) | h3) | h4)
  · rcases List.mem_flatMap.mp h1 with ⟨r, _, hr⟩
    cases r with
    | restrict p s =>
      cases s with
      | graphX m => exact sound_of_edge hr ⟨domRestrictGraph p m⟩
      | _ => cases hr
    | _ => cases hr
  · rcases List.mem_flatMap.mp h2 with ⟨r, _, hr⟩
    cases r with
    | restrict p s =>
      cases s with
      | reidxX m t => exact sound_of_edge hr ⟨domRestrictForallInst p m t⟩
      | _ => cases hr
    | _ => cases hr
  · rcases List.mem_flatMap.mp h3 with ⟨r, _, hr⟩
    cases r with
    | fcomp a b => exact sound_of_edge hr ⟨domCompForall a b⟩
    | _ => cases hr
  · rcases List.mem_flatMap.mp h4 with ⟨r, _, hr⟩
    cases r with
    | fcomp a b =>
      cases b with
      | graphX m => exact sound_of_edge hr ⟨domCompGraph a m⟩
      | _ => cases hr
    | _ => cases hr

theorem satFastStep_sound {Γ : DomTheory} {U : TermUniverse} {st : SatState}
    (hst : st.Sound Γ U) : (satFastStep U st).Sound Γ U := by
  have hstep := satStep_sound hst
  -- Reuse `satStepPredEdges` / `satStepIPredEdges` soundness via a helper check
  have hBasePredDom : ∀ e ∈ satStepPredEdges U st, e.2 < U.preds.length := by
    intro e he
    unfold satStepPredEdges at he
    simp only [List.mem_append] at he
    rcases he with (((((hdom | handI) | handM) | hdia) | hfe) | hpi)
    · rcases List.mem_flatMap.mp hdom with ⟨_, _, h1⟩
      rcases List.mem_flatMap.mp h1 with ⟨_, _, h2⟩
      split_ifs at h2; · exact mem_edgeOf_lt h2
      · cases h2
    · rcases List.mem_flatMap.mp handI with ⟨t, _, ht⟩
      cases t with
      | and _ _ =>
        rcases List.mem_flatMap.mp ht with ⟨_, _, h2⟩
        split_ifs at h2; · exact mem_edgeOf_lt h2
        · cases h2
      | _ => cases ht
    · rcases List.mem_flatMap.mp handM with ⟨t₁, _, ht₁⟩
      cases t₁ with
      | and _ _ =>
        rcases List.mem_flatMap.mp ht₁ with ⟨t₂, _, ht₂⟩
        cases t₂ with
        | and _ _ =>
          dsimp only at ht₂; split_ifs at ht₂; · exact mem_edgeOf_lt ht₂
          · cases ht₂
        | _ => cases ht₂
      | _ => cases ht₁
    · rcases List.mem_flatMap.mp hdia with ⟨t₁, _, ht₁⟩
      cases t₁ with
      | dia _ _ =>
        rcases List.mem_flatMap.mp ht₁ with ⟨t₂, _, ht₂⟩
        cases t₂ with
        | dia _ _ =>
          dsimp only at ht₂; split_ifs at ht₂; · exact mem_edgeOf_lt ht₂
          · cases ht₂
        | _ => cases ht₂
      | _ => cases ht₁
    · rcases List.mem_flatMap.mp hfe with ⟨_, _, h1⟩
      rcases List.mem_flatMap.mp h1 with ⟨_, _, h2⟩
      split_ifs at h2; · exact mem_edgeOf_lt h2
      · cases h2
    · rcases List.mem_flatMap.mp hpi with ⟨_, _, h1⟩
      rcases List.mem_flatMap.mp h1 with ⟨_, _, h2⟩
      split_ifs at h2; · exact mem_edgeOf_lt h2
      · cases h2
  have hBaseIPredDom : ∀ e ∈ satStepIPredEdges U st, e.2 < U.ipreds.length := by
    intro e he
    unfold satStepIPredEdges at he
    rcases List.mem_append.mp he with hfi | hni
    · rcases List.mem_flatMap.mp hfi with ⟨_, _, h1⟩
      rcases List.mem_flatMap.mp h1 with ⟨_, _, h2⟩
      split_ifs at h2; · exact mem_edgeOf_lt h2
      · cases h2
    · rcases List.mem_flatMap.mp hni with ⟨_, _, h1⟩
      split_ifs at h1; · exact mem_edgeOf_lt h1
      · cases h1
  have hFastPredDom : ∀ e ∈ satFastPredEdges U st, e.2 < U.preds.length := by
    intro e he
    simp only [satFastPredEdges, List.mem_append] at he
    rcases he with (((h1 | h2) | h3) | h4)
    · exact hBasePredDom e h1
    · rcases List.mem_flatMap.mp h2 with ⟨_, _, hp⟩
      split_ifs at hp; · exact mem_edgeOf_lt hp
      · cases hp
    · rcases List.mem_flatMap.mp h3 with ⟨_, _, h1'⟩
      rcases List.mem_flatMap.mp h1' with ⟨_, _, h2'⟩
      split_ifs at h2'; · exact mem_edgeOf_lt h2'
      · cases h2'
    · rcases List.mem_flatMap.mp h4 with ⟨r, _, hr⟩
      cases r with
      | fcomp _ _ =>
        dsimp only at hr; split_ifs at hr; · exact mem_edgeOf_lt hr
        · cases hr
      | _ => cases hr
  have hFastIPredDom : ∀ e ∈ satFastIPredEdges U st, e.2 < U.ipreds.length := by
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact hBaseIPredDom e h1
    · rcases List.mem_flatMap.mp h2 with ⟨_, _, h3⟩
      rcases List.mem_flatMap.mp h3 with ⟨r, _, hr⟩
      cases r with
      | reidxI _ _ =>
        dsimp only at hr; split_ifs at hr; · exact mem_edgeOf_lt hr
        · cases hr
      | _ => cases hr
  have hPredAddSound : MatSound (fun p q => Nonempty (DomProof Γ p q)) U.preds
      (addEdges st.predMat (satFastPredEdges U st)) := by
    refine matSound_addEdges hst.pred ?_
    intro e he
    simp only [satFastPredEdges, List.mem_append] at he
    rcases he with (((hbase | hnew1) | hnew2) | hnew3)
    · -- Every edge in `satStepPredEdges` is already sound via `satStep_sound`? Even cleaner, match directly:
      unfold satStepPredEdges at hbase
      simp only [List.mem_append] at hbase
      rcases hbase with (((((hdom | handI) | handM) | hdia) | hfe) | hpi)
      · rcases List.mem_flatMap.mp hdom with ⟨r, _, h1⟩
        rcases List.mem_flatMap.mp h1 with ⟨s, _, h2⟩
        split_ifs at h2 with hc
        · obtain ⟨d⟩ := holds_spec hst.rel hc; exact sound_of_edge h2 ⟨.domMono d⟩
        · cases h2
      · rcases List.mem_flatMap.mp handI with ⟨t, _, ht⟩
        cases t with
        | and p q =>
          rcases List.mem_flatMap.mp ht with ⟨r, _, h2⟩
          split_ifs at h2 with hc
          · have hpq := Bool.and_eq_true _ _ |>.mp hc
            obtain ⟨d₁⟩ := holds_spec hst.pred hpq.1
            obtain ⟨d₂⟩ := holds_spec hst.pred hpq.2
            exact sound_of_edge h2 ⟨.andIntro d₁ d₂⟩
          · cases h2
        | _ => cases ht
      · rcases List.mem_flatMap.mp handM with ⟨t₁, _, ht₁⟩
        cases t₁ with
        | and p₁ q₁ =>
          rcases List.mem_flatMap.mp ht₁ with ⟨t₂, _, ht₂⟩
          cases t₂ with
          | and p₂ q₂ =>
            dsimp only at ht₂
            split_ifs at ht₂ with hc
            · have hpq := Bool.and_eq_true _ _ |>.mp hc
              obtain ⟨d₁⟩ := holds_spec hst.pred hpq.1
              obtain ⟨d₂⟩ := holds_spec hst.pred hpq.2
              exact sound_of_edge ht₂ ⟨.andMono d₁ d₂⟩
            · cases ht₂
          | _ => cases ht₂
        | _ => cases ht₁
      · rcases List.mem_flatMap.mp hdia with ⟨t₁, _, ht₁⟩
        cases t₁ with
        | dia r p =>
          rcases List.mem_flatMap.mp ht₁ with ⟨t₂, _, ht₂⟩
          cases t₂ with
          | dia r' q =>
            dsimp only at ht₂
            split_ifs at ht₂ with hc
            · have hpq := Bool.and_eq_true _ _ |>.mp hc
              have hrr : r' = r := beq_iff_eq.mp hpq.1
              subst hrr
              obtain ⟨d⟩ := holds_spec hst.pred hpq.2
              exact sound_of_edge ht₂ ⟨.diaMono _ d⟩
            · cases ht₂
          | _ => cases ht₂
        | _ => cases ht₁
      · rcases List.mem_flatMap.mp hfe with ⟨u, _, h1⟩
        rcases List.mem_flatMap.mp h1 with ⟨p, _, h2⟩
        split_ifs at h2 with hc
        · obtain ⟨d⟩ := holds_spec hst.ipred hc; exact sound_of_edge h2 ⟨.forallElim d⟩
        · cases h2
      · rcases List.mem_flatMap.mp hpi with ⟨u, _, h1⟩
        rcases List.mem_flatMap.mp h1 with ⟨p, _, h2⟩
        split_ifs at h2 with hc
        · have h12 := Bool.and_eq_true _ _ |>.mp hc
          obtain ⟨d₁⟩ := holds_spec hst.pred h12.1
          obtain ⟨d₂⟩ := holds_spec hst.pred h12.2
          exact sound_of_edge h2 ⟨.natParamInduct d₁ d₂⟩
        · cases h2
    · rcases List.mem_flatMap.mp hnew1 with ⟨p, _, hp⟩
      split_ifs at hp with hc
      · have h12 := Bool.and_eq_true _ _ |>.mp hc
        obtain ⟨d₁⟩ := holds_spec hst.pred h12.1
        obtain ⟨d₂⟩ := holds_spec hst.ipred h12.2
        exact sound_of_edge hp ⟨natForallInduct d₁ d₂⟩
      · cases hp
    · rcases List.mem_flatMap.mp hnew2 with ⟨u, _, h1'⟩
      rcases List.mem_flatMap.mp h1' with ⟨v, _, h2'⟩
      split_ifs at h2' with hc
      · obtain ⟨d⟩ := holds_spec hst.ipred hc
        exact sound_of_edge h2' ⟨paramMono d⟩
      · cases h2'
    · rcases List.mem_flatMap.mp hnew3 with ⟨r, _, hr⟩
      cases r with
      | fcomp a b =>
        dsimp only at hr
        split_ifs at hr with hc
        · have h12 := Bool.and_eq_true _ _ |>.mp hc
          obtain ⟨d₁⟩ := holds_spec hst.pred h12.1
          obtain ⟨d₂⟩ := holds_spec hst.pred h12.2
          exact sound_of_edge hr ⟨domCompTotal d₁ d₂⟩
        · cases hr
      | _ => cases hr
  have hIPredAddSound : MatSound (fun u v => Nonempty (IDomProof Γ u v)) U.ipreds
      (addEdges st.ipredMat (satFastIPredEdges U st)) := by
    refine matSound_addEdges hst.ipred ?_
    intro e he
    rcases List.mem_append.mp he with hbase | hnew
    · unfold satStepIPredEdges at hbase
      rcases List.mem_append.mp hbase with hfi | hni
      · rcases List.mem_flatMap.mp hfi with ⟨u, _, h1⟩
        rcases List.mem_flatMap.mp h1 with ⟨p, _, h2⟩
        split_ifs at h2 with hc
        · obtain ⟨d⟩ := holds_spec hst.pred hc; exact sound_of_edge h2 ⟨.forallIntro d⟩
        · cases h2
      · rcases List.mem_flatMap.mp hni with ⟨u, _, h1⟩
        split_ifs at h1 with hc
        · have h12 := Bool.and_eq_true _ _ |>.mp hc
          obtain ⟨d₁⟩ := holds_spec hst.ipred h12.1
          obtain ⟨d₂⟩ := holds_spec hst.ipred h12.2
          exact sound_of_edge h1 ⟨.natInduct d₁ d₂⟩
        · cases h1
    · rcases List.mem_flatMap.mp hnew with ⟨u, _, h1⟩
      rcases List.mem_flatMap.mp h1 with ⟨r, _, hr⟩
      cases r with
      | reidxI m s =>
        dsimp only at hr
        split_ifs at hr with hc
        · obtain ⟨d⟩ := holds_spec hst.pred hc
          exact sound_of_edge hr ⟨domReidxIForall d⟩
        · cases hr
      | _ => cases hr
  have hPredAddDom := dom_addEdges hst.predDom hFastPredDom
  have hIPredAddDom := dom_addEdges hst.ipredDom hFastIPredDom
  refine ⟨hstep.rel, ?_, ?_, hstep.relDom, ?_, ?_⟩
  · exact matSound_transStep (fun _ _ _ ⟨d₁⟩ ⟨d₂⟩ => ⟨.trans d₁ d₂⟩)
      (matSound_transStep (fun _ _ _ ⟨d₁⟩ ⟨d₂⟩ => ⟨.trans d₁ d₂⟩) hPredAddSound hPredAddDom)
      (dom_transStep hPredAddDom)
  · exact matSound_transStep (fun _ _ _ ⟨d₁⟩ ⟨d₂⟩ => ⟨.trans d₁ d₂⟩) hIPredAddSound hIPredAddDom
  · exact dom_transStep (dom_transStep hPredAddDom)
  · exact dom_transStep hIPredAddDom

theorem saturateFast_sound (fuel : ℕ) (U : TermUniverse) (Γ : DomTheory) :
    (saturateFast fuel U Γ).Sound Γ U := by
  induction fuel with
  | zero => exact satFastInit_sound Γ U
  | succ n ih => exact satFastStep_sound ih

/-! ## End-to-end generic discovery function (`discover`) and soundness -/

/-- **Generic end-to-end proof discovery:**
given ONLY a fuel budget, ground relational axioms `Γ`, and a target inequality
`goal`, invents a `TermUniverse` via `inventUniverse Γ goal` and runs
`saturateFast`. Completely independent of any reference proof! -/
def discover (fuel : ℕ) (Γ : DomTheory) (goal : FPred × FPred) : Bool :=
  let U := inventUniverse Γ goal
  holds U.preds (saturateFast fuel U Γ).predMat goal.1 goal.2

/-- **Soundness of `discover`:** whenever `discover fuel Γ goal = true`,
there exists a valid Layer-II `DomProof` (hence Layer-I `RelProof`, hence
semantic inequality in `Hstar.Observation.Completion`) of `goal` from `Γ`. -/
theorem discover_sound {fuel : ℕ} {Γ : DomTheory} {goal : FPred × FPred}
    (h : discover fuel Γ goal = true) :
    Nonempty (DomProof Γ goal.1 goal.2) :=
  holds_spec (saturateFast_sound fuel (inventUniverse Γ goal) Γ).pred h

/-! ## Fixed-point convergence vs. fuel exhaustion -/

theorem saturateFast_fixedPoint {U : TermUniverse} {Γ : DomTheory} {k : ℕ}
    (hfix : satFastStep U (saturateFast k U Γ) = saturateFast k U Γ) :
    ∀ n, saturateFast (k + n) U Γ = saturateFast k U Γ := by
  intro n
  induction n with
  | zero => rfl
  | succ m ih =>
    change satFastStep U (saturateFast (k + m) U Γ) = saturateFast k U Γ
    rw [ih, hfix]

/-! ## Benchmark 1 (Ackermann) + 3 independent generalization benchmarks + fixed-point failure control -/

set_option maxRecDepth 8192 in
/-- **Fuel-budget exhaustion vs. discovery:** Ackermann is not yet derived at round 3,
even though round 3 is not a fixed point. -/
theorem ackermann_fuel3_false :
    discover 3 ackDomTheory (.top, ackT) = false := rfl

set_option maxRecDepth 8192 in
/-- **Benchmark 1 — Ackermann totality discovered from axioms and goal alone at round 4!** -/
theorem ackermann_discovered :
    discover 4 ackDomTheory (.top, ackT) = true := rfl

/-- **Ackermann Totality Certified by Problem-Independent Discovery:**
zero reference proof, zero supplied invariants! -/
theorem ackFix_total_discovered (m n : ℕ) :
    ∃ k : ℕ, app ackFix (embed (Algebra.pair (num m) (num n))) = embed (num k) := by
  obtain ⟨d⟩ := discover_sound ackermann_discovered
  have hsem := d.sound ackDomModels
  have hprop := ((FPred.top.compile.classifies ackOpEnv).le_iff
    (ackT.compile.classifies ackOpEnv)).mpr hsem
  obtain ⟨k, hk⟩ := hprop (m, n) trivial
  change (app ackFix (embed (Algebra.pair (numeral m) (numeral n))) = embed (numeral k)) at hk
  rw [Reach.numeral_eq, Reach.numeral_eq, Reach.numeral_eq] at hk
  exact ⟨k, hk⟩

/-- **Benchmark 2 — Recursive addition totality (`add(0, n) = n`, `add(m+1, n) = add(m, n) + 1`):**
1st-coordinate induction with graph composition, zero nested recursion. -/
def addR : FRel := .atom 0
def addTheory : DomTheory :=
  [ (.restrict (.param .zero) (.graphX .id), addR)
  , (.fcomp addR (.graphX .succ), .reidxI .succ addR)
  ]

set_option maxRecDepth 8192 in
theorem add_discovered :
    discover 3 addTheory (.top, .dom addR) = true := rfl

/-- **Benchmark 3 — Parameterized 2nd-coordinate countdown / recursion (`f(m, 0) = 0`, `f(m, n+1) = f(m, n) + 1`):**
requires 2nd-coordinate induction (`natParamInduct` with `U = top`), NOT 1st-coordinate induction! -/
def countR : FRel := .atom 0
def countdownTheory : DomTheory :=
  [ (.restrict .zeroX (.graphX (.const 0)), countR)
  , (.fcomp countR (.graphX .succ), .reidxX .succ countR)
  ]

set_option maxRecDepth 8192 in
theorem countdown_discovered :
    discover 2 countdownTheory (.top, .dom countR) = true := rfl

/-- **Benchmark 4 — Sequential composition of two recursive programs (`H = F ;_I G`):**
`F` defined by 1st-coord recursion, `G` defined by 2nd-coord recursion, and `F ;_I G ≤ H`.
Tests cross-program composition via `domCompTotal` / `domCompForall`! -/
def progF : FRel := .atom 0
def progG : FRel := .atom 1
def progH : FRel := .atom 2
def seqCompTheory : DomTheory :=
  [ (.restrict (.param .zero) (.graphX .id), progF)
  , (.fcomp progF (.graphX .succ), .reidxI .succ progF)
  , (.restrict .zeroX (.graphX (.const 0)), progG)
  , (.fcomp progG (.graphX .succ), .reidxX .succ progG)
  , (.fcomp progF progG, progH)
  ]

set_option maxRecDepth 8192 in
theorem seqComp_discovered :
    discover 4 seqCompTheory (.top, .dom progH) = true := rfl

/-- **Benchmark 5 (Negative control — semantic unprovability / permanent discovery failure):**
a partial countdown `f(m, n+1) = f(m, n) + 1` with no base case at `n = 0`.
Satisfied by the empty relation (`emptyRelEnv`), hence unprovable in `DomProof` and
undiscoverable for *every* fuel budget `n : ℕ` (contrasting with `ackermann_fuel3_false`,
which fails only due to fuel exhaustion before round 4). -/
def partialTheory : DomTheory :=
  [ (.fcomp countR (.graphX .succ), .reidxX .succ countR) ]

private def emptyRelEnv : RelEnv where
  prop := fun _ _ _ => False
  cls := fun _ A => botClass A.testable
  valid := fun _ A => classifies_botClass A.testable

private theorem emptyRelEnv_models_partial : RelModels emptyRelEnv partialTheory.compile := by
  intro e he
  simp only [DomTheory.compile, partialTheory, List.mem_append, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with hpeano | ⟨⟨r, s⟩, hr, rfl⟩
  · exact peanoTheory_models emptyRelEnv e hpeano
  · cases hr
    refine ((FRel.compile _ |>.classifies emptyRelEnv).le_iff
      (FRel.compile _ |>.classifies emptyRelEnv)).mp ?_
    intro ⟨⟨m, n⟩, k⟩ h
    rcases h with ⟨y, hfalse, _⟩
    exact False.elim hfalse

/-- No `DomProof` (of any width or shape) can derive totality from `partialTheory`. -/
theorem partial_unprovable : IsEmpty (DomProof partialTheory .top (.dom countR)) := by
  refine ⟨fun d => ?_⟩
  have hsem := d.sound emptyRelEnv_models_partial
  have hprop := ((FPred.top.compile.classifies emptyRelEnv).le_iff
    ((FPred.dom countR).compile.classifies emptyRelEnv)).mpr hsem
  obtain ⟨k, hk⟩ := hprop (0, 0) trivial
  exact hk

/-- Permanent failure across every fuel budget `n : ℕ`, contrasting with
`ackermann_fuel3_false` (mere fuel exhaustion before round 4). -/
theorem partial_never_discovered (n : ℕ) :
    discover n partialTheory (.top, .dom countR) = false := by
  cases h : discover n partialTheory (.top, .dom countR) with
  | false => rfl
  | true => exact False.elim (partial_unprovable.false (discover_sound h).some)

end Hstar.Observation.Completion.DomainAlg
