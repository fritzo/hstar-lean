module

public import Hstar.Oracle.PeanoInterpretation

/-! # Positive inductive definitions ($\mathrm{ID}_1$): obstruction, minimal repair, and interpretation

Investigates the proof-theoretic boundary between accessibility-based inductive
generation (`ig`, corresponding to $\Phi(Q) = D \land \Box_R Q$) and general
positive arithmetical inductive definitions ($\mathrm{ID}_1$).

## Main results

1. **Exact algebraic obstruction (`relBoxIn_preserves_iInf`, `disjunctive_not_box_representable`,
   `existential_not_box_representable`):**
   Every accessibility operator $Q \mapsto D \land \Box_R Q$ preserves arbitrary
   non-empty intersections. Consequently, neither binary disjunctive branching
   $\Phi_\lor(Q)(n) := Q(n+1) \lor Q(n+2)$ nor existential branching
   $\Phi_\exists(Q)(n) := \exists k,\ Q(n+k+1)$ can be represented directly as
   $D \land \Box_R Q$ on `ℕ` (without enlarging the state space to auxiliary
   strategy/proof-tree states).

2. **Minimal semantic repair in `Hstar.Observation.Completion` (`lfpClass`):**
   For any `DiscreteTestable α` and monotone operator $\Phi : (\alpha \to \mathrm{Prop}) \to (\alpha \to \mathrm{Prop})$,
   `lfpClass T Φ` realizes the Knaster-Tarski least fixed point $\mu\Phi$ as a
   `Classifies` predicate (`classifies_lfpClass`, `lfpClass_closed`, `lfpClass_induct`),
   strictly generalizing `igPred` (`lfpClass_eq_igPred`).

3. **Minimal syntactic repair (`MuProof`) and full $\mathrm{ID}_1$ interpretation (`interpretID1`):**
   Adding ONLY the two 1-variable least-fixed-point rules `muClosed` ($\Phi(I_\Phi) \le I_\Phi$)
   and `muInduct` ($\Phi(q) \le q \implies I_\Phi \le q$) on `.nat` to `RelProof` yields:
   - Exact soundness in `Hstar.Observation.Completion` (`MuProof.sound`),
   - Conservative embedding of all `RelProof paTheory` derivations (`MuProof.ofRel`),
   - Derived arbitrary-parameter $\mathrm{ID}_1$ induction from unparameterized `muInduct`,
   - Full syntactic interpretation `interpretID1` of classical $\mathrm{ID}_1$
     (arbitrary positive arithmetical operators with `∧`, `∨`, `∃`, `∀`, constant-antecedent `→`,
     plus full PA induction over $\mathrm{ID}_1$ formulas with arbitrary parameters), and
   - Exact semantic faithfulness (`translateID1_prop_iff`, `id1_sound_in_completion`).
-/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion.PosInd

open Hstar.Observation.Completion
open Hstar.Observation.Completion.RelHorn
open Hstar.Observation.Completion.Peano
open Hstar.TestingLogic.Testable

/-! ## Part 1: Exact algebraic obstruction for `D ∧ Box_R` under disjunctive / existential branching -/

/-- Semantic predicate transformer of accessibility `D ∧ Box_R` on `α`. -/
def boxOpProp {α : Type} (D : α → Prop) (R : α × α → Prop) (Q : α → Prop) (x : α) : Prop :=
  D x ∧ ∀ y, R (x, y) → D y → Q y

/-- **Complete multiplicativity of `D ∧ Box_R`:**
every accessibility transformer preserves arbitrary non-empty intersections. -/
theorem relBoxIn_preserves_iInf {α ι : Type} [Nonempty ι]
    (D : α → Prop) (R : α × α → Prop) (Q : ι → α → Prop) (x : α) :
    boxOpProp D R (fun y => ∀ i, Q i y) x ↔ ∀ i, boxOpProp D R (Q i) x := by
  constructor
  · intro ⟨hD, hBox⟩ i
    exact ⟨hD, fun y hR hDy => hBox y hR hDy i⟩
  · intro hAll
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact ⟨(hAll i₀).1, fun y hR hDy i => (hAll i).2 y hR hDy⟩

/-- Binary disjunctive positive operator `Φ_∨(Q)(n) := Q(n + 1) ∨ Q(n + 2)`. -/
def disjOp (Q : ℕ → Prop) (n : ℕ) : Prop := Q (n + 1) ∨ Q (n + 2)

/-- **Obstruction Theorem 1 (Disjunctive branching):**
`Q(n + 1) ∨ Q(n + 2)` cannot be represented as `D(n) ∧ ∀ y, R(n, y) → D(y) → Q(y)`
for ANY `D : ℕ → Prop` and `R : ℕ × ℕ → Prop`. -/
theorem disjunctive_not_box_representable :
    ¬ ∃ (D : ℕ → Prop) (R : ℕ × ℕ → Prop), ∀ Q n, disjOp Q n ↔ boxOpProp D R Q n := by
  rintro ⟨D, R, hRep⟩
  let Q : Bool → ℕ → Prop := fun b m => if b then m = 1 else m = 2
  have hAll : ∀ b : Bool, boxOpProp D R (Q b) 0 := by
    intro b
    rw [← hRep (Q b) 0]
    cases b
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hInf : boxOpProp D R (fun m => ∀ b : Bool, Q b m) 0 :=
    (relBoxIn_preserves_iInf D R Q 0).mpr hAll
  have hDisj : disjOp (fun m => ∀ b : Bool, Q b m) 0 := (hRep _ 0).mpr hInf
  rcases hDisj with h1 | h2
  · exact absurd (h1 false) (by decide)
  · exact absurd (h2 true) (by decide)

/-- Existential branching positive operator `Φ_∃(Q)(n) := ∃ k, Q(n + k + 1)`. -/
def existsOp (Q : ℕ → Prop) (n : ℕ) : Prop := ∃ k : ℕ, Q (n + k + 1)

/-- **Obstruction Theorem 2 (Existential branching):**
`∃ k, Q(n + k + 1)` cannot be represented as `D(n) ∧ ∀ y, R(n, y) → D(y) → Q(y)`
for ANY `D : ℕ → Prop` and `R : ℕ × ℕ → Prop`. -/
theorem existential_not_box_representable :
    ¬ ∃ (D : ℕ → Prop) (R : ℕ × ℕ → Prop), ∀ Q n, existsOp Q n ↔ boxOpProp D R Q n := by
  rintro ⟨D, R, hRep⟩
  let Q : Bool → ℕ → Prop := fun b m => if b then m = 1 else m = 2
  have hAll : ∀ b : Bool, boxOpProp D R (Q b) 0 := by
    intro b
    rw [← hRep (Q b) 0]
    cases b
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
  have hInf : boxOpProp D R (fun m => ∀ b : Bool, Q b m) 0 :=
    (relBoxIn_preserves_iInf D R Q 0).mpr hAll
  obtain ⟨k, hk⟩ := (hRep _ 0).mpr hInf
  have ht : 0 + k + 1 = 1 := hk true
  have hf : 0 + k + 1 = 2 := hk false
  omega

/-! ## Part 2: Minimal semantic repair in `Hstar.Observation.Completion` (`lfpClass`) -/

/-- Impredicative Knaster-Tarski least fixed point of a predicate transformer `Φ`. -/
def lfpProp {α : Type} (Φ : (α → Prop) → (α → Prop)) (a : α) : Prop :=
  ∀ Q : α → Prop, (∀ x, Φ Q x → Q x) → Q a

theorem lfpProp_induct {α : Type} {Φ : (α → Prop) → (α → Prop)} {Q : α → Prop}
    (h : ∀ x, Φ Q x → Q x) : ∀ a, lfpProp Φ a → Q a :=
  fun _ ha => ha Q h

theorem lfpProp_closed {α : Type} {Φ : (α → Prop) → (α → Prop)} (hMono : Monotone Φ) :
    ∀ x, Φ (lfpProp Φ) x → lfpProp Φ x := by
  intro x hx Q hQ
  refine hQ x (hMono (fun y hy => hy Q hQ) x hx)

/-- Completed classification realizing the least fixed point `μΦ` on any `DiscreteTestable α`. -/
def lfpClass {α : Type} (T : DiscreteTestable α) (Φ : (α → Prop) → (α → Prop)) : Completion :=
  app (embed (classifyEnum T)) (pureBoxes T.toTestable (lfpProp Φ))

theorem classifies_lfpClass {α : Type} (T : DiscreteTestable α)
    (Φ : (α → Prop) → (α → Prop)) :
    Classifies T.toTestable (lfpProp Φ) (lfpClass T Φ) :=
  classifies_pureBoxes T (lfpProp Φ)

/-- Semantic closure law in `Completion`: `Φ(μΦ) ≤ μΦ`. -/
theorem lfpClass_closed {α : Type} {T : DiscreteTestable α} {Φ : (α → Prop) → (α → Prop)}
    (hMono : Monotone Φ) {c : Completion} (hc : Classifies T.toTestable (Φ (lfpProp Φ)) c) :
    c ≤ lfpClass T Φ :=
  (hc.le_iff (classifies_lfpClass T Φ)).mp (lfpProp_closed hMono)

/-- Semantic induction law in `Completion`: `Φ(Q) ≤ Q ⟹ μΦ ≤ Q`. -/
theorem lfpClass_induct {α : Type} {T : DiscreteTestable α} {Φ : (α → Prop) → (α → Prop)}
    {Q : α → Prop} {q c : Completion}
    (hq : Classifies T.toTestable Q q) (hc : Classifies T.toTestable (Φ Q) c)
    (hle : c ≤ q) :
    lfpClass T Φ ≤ q :=
  ((classifies_lfpClass T Φ).le_iff hq).mp (lfpProp_induct ((hc.le_iff hq).mpr hle))

/-- **`lfpClass` strictly subsumes `igPred`:**
for `Φ(Q) = D ∧ Box_R Q`, `lfpClass T Φ = igPred T d r` in `Hstar.Observation.Completion`. -/
theorem lfpClass_eq_igPred {α : Type} {T : DiscreteTestable α}
    {D : α → Prop} {R : α × α → Prop} {d r : Completion}
    (hd : Classifies T.toTestable D d) (hr : Classifies (DiscreteTestable.prod T T).toTestable R r) :
    lfpClass T (boxOpProp D R) = igPred T d r := by
  have hAcc : ∀ a, lfpProp (boxOpProp D R) a ↔ AccIn D (fun y x => R (x, y)) a := by
    intro a
    constructor
    · intro ha
      exact ha (AccIn D (fun y x => R (x, y)))
        (fun x ⟨hDx, hBox⟩ => AccIn.intro x hDx (fun y hDy hR => hBox y hR hDy))
    · intro hacc Q hQ
      induction hacc with
      | intro x hDx _ ih => exact hQ x ⟨hDx, fun y hR hDy => ih y hDy hR⟩
  have hc1 : Classifies T.toTestable (AccIn D (fun y x => R (x, y))) (lfpClass T (boxOpProp D R)) := by
    have h := classifies_lfpClass T (boxOpProp D R)
    rwa [show lfpProp (boxOpProp D R) = AccIn D (fun y x => R (x, y)) from
      funext fun a => propext (hAcc a)] at h
  exact hc1.unique (classifies_igPred hd hr)

/-! ## Part 3: Standard positive arithmetical inductive definitions (`ID_1`) -/

/-- Syntactically positive arithmetical formulas in `n` object variables over a single
strictly positive unary predicate variable `X`.
Allows arbitrary classical `PAForm`s (in `pa` and as antecedents of `impPA`),
positive occurrences `recVar t` (`X(t)`), `∧`, `∨`, `∀`, and `∃`. -/
inductive PosForm : ℕ → Type where
  | pa {n : ℕ} (φ : PAForm n) : PosForm n
  | recVar {n : ℕ} (t : PATerm n) : PosForm n
  | and {n : ℕ} (φ ψ : PosForm n) : PosForm n
  | or {n : ℕ} (φ ψ : PosForm n) : PosForm n
  | impPA {n : ℕ} (α : PAForm n) (ψ : PosForm n) : PosForm n
  | all {n : ℕ} (φ : PosForm (n + 1)) : PosForm n
  | ex {n : ℕ} (φ : PosForm (n + 1)) : PosForm n

/-- Standard `ℕ` evaluation of a `PosForm` given an interpretation `X : ℕ → Prop` of `recVar`. -/
def evalPos (X : ℕ → Prop) : {n : ℕ} → (Fin n → ℕ) → PosForm n → Prop
  | _, v, .pa φ => evalForm v φ
  | _, v, .recVar t => X (evalTerm v t)
  | _, v, .and φ ψ => evalPos X v φ ∧ evalPos X v ψ
  | _, v, .or φ ψ => evalPos X v φ ∨ evalPos X v ψ
  | _, v, .impPA α ψ => evalForm v α → evalPos X v ψ
  | _, v, .all φ => ∀ k : ℕ, evalPos X (Fin.cases k v) φ
  | _, v, .ex φ => ∃ k : ℕ, evalPos X (Fin.cases k v) φ

theorem evalPos_mono {X Y : ℕ → Prop} (hXY : ∀ m, X m → Y m) :
    {n : ℕ} → (v : Fin n → ℕ) → (φ : PosForm n) → evalPos X v φ → evalPos Y v φ
  | _, _, .pa _, h => h
  | _, v, .recVar t, h => hXY (evalTerm v t) h
  | _, v, .and φ ψ, h => And.intro (evalPos_mono hXY v φ h.1) (evalPos_mono hXY v ψ h.2)
  | _, v, .or φ ψ, h => Or.elim h
      (fun h1 => Or.inl (evalPos_mono hXY v φ h1))
      (fun h2 => Or.inr (evalPos_mono hXY v ψ h2))
  | _, v, .impPA _ ψ, h => fun ha => evalPos_mono hXY v ψ (h ha)
  | _, v, .all φ, h => fun k => evalPos_mono hXY (Fin.cases k v) φ (h k)
  | _, v, .ex φ, h => Exists.elim h fun k hk => Exists.intro k (evalPos_mono hXY (Fin.cases k v) φ hk)

/-- Unary monotone predicate transformer on `ℕ` denoted by a closed `Φ : PosForm 1`. -/
def evalPosOp (Φ : PosForm 1) (X : ℕ → Prop) (x : ℕ) : Prop :=
  evalPos X (fun _ => x) Φ

theorem evalPosOp_monotone (Φ : PosForm 1) : Monotone (evalPosOp Φ) :=
  fun _ _ hXY x hx => evalPos_mono hXY (fun _ => x) Φ hx

/-- Standard formulas of the theory $\mathrm{ID}_1$: classical first-order arithmetic
extended with least fixed-point predicates `I_Φ(t)` for every positive operator `Φ : PosForm 1`. -/
inductive ID1Form : ℕ → Type where
  | eq {n : ℕ} (t₁ t₂ : PATerm n) : ID1Form n
  | bot {n : ℕ} : ID1Form n
  | impl {n : ℕ} (φ ψ : ID1Form n) : ID1Form n
  | all {n : ℕ} (φ : ID1Form (n + 1)) : ID1Form n
  | lfp {n : ℕ} (Φ : PosForm 1) (t : PATerm n) : ID1Form n

/-- Standard classical abbreviations inside `ID1Form`. -/
def ID1Form.neg {n : ℕ} (φ : ID1Form n) : ID1Form n := .impl φ .bot
def ID1Form.and {n : ℕ} (φ ψ : ID1Form n) : ID1Form n := .neg (.impl φ (.neg ψ))
def ID1Form.or {n : ℕ} (φ ψ : ID1Form n) : ID1Form n := .impl (.neg φ) ψ
def ID1Form.ex {n : ℕ} (φ : ID1Form (n + 1)) : ID1Form n := .neg (.all (.neg φ))

def paToID1 : {n : ℕ} → PAForm n → ID1Form n
  | _, .eq t₁ t₂ => .eq t₁ t₂
  | _, .bot => .bot
  | _, .impl φ ψ => .impl (paToID1 φ) (paToID1 ψ)
  | _, .all φ => .all (paToID1 φ)

def substID1 {m n : ℕ} (σ : Fin m → PATerm n) : ID1Form m → ID1Form n
  | .eq t₁ t₂ => .eq (substTerm σ t₁) (substTerm σ t₂)
  | .bot => .bot
  | .impl φ ψ => .impl (substID1 σ φ) (substID1 σ ψ)
  | .all φ => .all (substID1 (liftSubst σ) φ)
  | .lfp Φ t => .lfp Φ (substTerm σ t)

def wkID1 {n : ℕ} (φ : ID1Form n) : ID1Form (n + 1) := substID1 (wkSubst n) φ

def substID1Zero {n : ℕ} (t : PATerm n) (φ : ID1Form (n + 1)) : ID1Form n :=
  substID1 (subst0 t) φ

/-- Shift a term from `k` variables into the top `k` variables of `k + m` (leaving `m` parameters below). -/
def shiftTerm (m : ℕ) {k : ℕ} : PATerm k → PATerm (m + k) :=
  substTerm (fun i => .var ⟨i.1, by omega⟩)

def shiftPA (m : ℕ) {k : ℕ} : PAForm k → PAForm (m + k) :=
  substForm (fun i => .var ⟨i.1, by omega⟩)

/-- Instantiate `Q : ID1Form (m + 1)` (with `m` free parameters) at term `t : PATerm (m + k)`
in context `m + k`, preserving the `m` parameters at indices `k .. k + m - 1`. -/
def paramSubst (m k : ℕ) (t : PATerm (m + k)) : Fin (m + 1) → PATerm (m + k) :=
  Fin.cases t (fun j => .var ⟨j.1 + k, by omega⟩)

/-- Substitute an arbitrary `ID1Form (m + 1)` predicate `Q` (with `m` parameters)
for `recVar` inside a `PosForm k`, producing an `ID1Form (m + k)`. -/
def instPosAux {m : ℕ} (Q : ID1Form (m + 1)) : {k : ℕ} → PosForm k → ID1Form (m + k)
  | _, .pa α => paToID1 (shiftPA m α)
  | k, .recVar t => substID1 (paramSubst m k (shiftTerm m t)) Q
  | _, .and φ ψ => .and (instPosAux Q φ) (instPosAux Q ψ)
  | _, .or φ ψ => .or (instPosAux Q φ) (instPosAux Q ψ)
  | _, .impPA α ψ => .impl (paToID1 (shiftPA m α)) (instPosAux Q ψ)
  | _, .all φ => .all (instPosAux Q φ)
  | _, .ex φ => .ex (instPosAux Q φ)

/-- Instantiate a closed positive operator `Φ : PosForm 1` with a parameterized formula
`Q : ID1Form (m + 1)`, yielding `Φ(Q, x)` as an `ID1Form (m + 1)`. -/
def instPos {m : ℕ} (Φ : PosForm 1) (Q : ID1Form (m + 1)) : ID1Form (m + 1) :=
  instPosAux Q Φ

/-- Standard `ℕ` evaluation of `ID1Form` (interpreting `I_Φ` by `lfpProp (evalPosOp Φ)`). -/
def evalID1 : {n : ℕ} → (Fin n → ℕ) → ID1Form n → Prop
  | _, v, .eq t₁ t₂ => evalTerm v t₁ = evalTerm v t₂
  | _, _, .bot => False
  | _, v, .impl φ ψ => evalID1 v φ → evalID1 v ψ
  | _, v, .all φ => ∀ k : ℕ, evalID1 (Fin.cases k v) φ
  | _, v, .lfp Φ t => lfpProp (evalPosOp Φ) (evalTerm v t)

/-- Standard Hilbert-style deductive system for $\mathrm{ID}_1$:
full classical first-order Peano Arithmetic over `ID1Form` (including arbitrary-parameter
induction over `ID1Form`), PLUS closure and arbitrary-parameter induction for every
positive arithmetical operator `Φ : PosForm 1`. -/
inductive ID1Deriv : {n : ℕ} → ID1Form n → Type where
  | axK {n : ℕ} (φ ψ : ID1Form n) : ID1Deriv (.impl φ (.impl ψ φ))
  | axS {n : ℕ} (φ ψ χ : ID1Form n) :
      ID1Deriv (.impl (.impl φ (.impl ψ χ)) (.impl (.impl φ ψ) (.impl φ χ)))
  | axDNE {n : ℕ} (φ : ID1Form n) : ID1Deriv (.impl (.impl (.impl φ .bot) .bot) φ)
  | mp {n : ℕ} {φ ψ : ID1Form n} : ID1Deriv (.impl φ ψ) → ID1Deriv φ → ID1Deriv ψ
  | allElim {n : ℕ} (φ : ID1Form (n + 1)) (t : PATerm n) :
      ID1Deriv (.impl (.all φ) (substID1Zero t φ))
  | allDist {n : ℕ} (φ ψ : ID1Form (n + 1)) :
      ID1Deriv (.impl (.all (.impl φ ψ)) (.impl (.all φ) (.all ψ)))
  | allWk {n : ℕ} (φ : ID1Form n) : ID1Deriv (.impl φ (.all (wkID1 φ)))
  | gen {n : ℕ} {φ : ID1Form (n + 1)} : ID1Deriv φ → ID1Deriv (.all φ)
  | eqRefl {n : ℕ} (t : PATerm n) : ID1Deriv (.eq t t)
  | eqSubst {n : ℕ} (t₁ t₂ : PATerm n) (φ : ID1Form (n + 1)) :
      ID1Deriv (.impl (.eq t₁ t₂) (.impl (substID1Zero t₂ φ) (substID1Zero t₁ φ)))
  | paSuccNeZero {n : ℕ} (t : PATerm n) : ID1Deriv (.impl (.eq (.succ t) .zero) .bot)
  | paSuccInj {n : ℕ} (t₁ t₂ : PATerm n) :
      ID1Deriv (.impl (.eq (.succ t₁) (.succ t₂)) (.eq t₁ t₂))
  | paAddZero {n : ℕ} (t : PATerm n) : ID1Deriv (.eq (.add t .zero) t)
  | paAddSucc {n : ℕ} (t₁ t₂ : PATerm n) :
      ID1Deriv (.eq (.add t₁ (.succ t₂)) (.succ (.add t₁ t₂)))
  | paMulZero {n : ℕ} (t : PATerm n) : ID1Deriv (.eq (.mul t .zero) .zero)
  | paMulSucc {n : ℕ} (t₁ t₂ : PATerm n) :
      ID1Deriv (.eq (.mul t₁ (.succ t₂)) (.add (.mul t₁ t₂) t₁))
  | paInduct {n : ℕ} (φ : ID1Form (n + 1)) :
      ID1Deriv (.impl (substID1Zero .zero φ)
        (.impl (.all (.impl φ (substID1 (succVar0 n) φ))) (.all φ)))
  /-- $\mathrm{ID}_1$ closure axiom: `∀ x, Φ(I_Φ, x) → I_Φ(x)`. -/
  | id1Closed (Φ : PosForm 1) :
      ID1Deriv (.all (.impl (instPos (m := 0) Φ (.lfp Φ (.var 0))) (.lfp Φ (.var 0))))
  /-- $\mathrm{ID}_1$ induction schema with arbitrary `n` free parameters:
  `(∀ x, Φ(Q, x) → Q(x)) → ∀ x, I_Φ(x) → Q(x)`. -/
  | id1Induct {n : ℕ} (Φ : PosForm 1) (Q : ID1Form (n + 1)) :
      ID1Deriv (.impl (.all (.impl (instPos Φ Q) Q)) (.all (.impl (.lfp Φ (.var 0)) Q)))

/-! ## Part 4: Self-contained injective numbering of `PosForm 1` for `RPred.atom` -/

/-- Simple injective pairing `ℕ × ℕ → ℕ` (`2^a * (2*b + 1)`). -/
def natPair (a b : ℕ) : ℕ := 2 ^ a * (2 * b + 1)

theorem natPair_inj {a₁ b₁ a₂ b₂ : ℕ} (h : natPair a₁ b₁ = natPair a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  induction a₁ generalizing a₂ with
  | zero =>
    cases a₂ with
    | zero => simp only [natPair, Nat.pow_zero, Nat.one_mul] at h; exact ⟨rfl, by omega⟩
    | succ a₂ =>
      simp only [natPair, Nat.pow_zero, Nat.one_mul, Nat.pow_succ] at h
      have hmod := congrArg (· % 2) h
      rw [Nat.mul_assoc, Nat.mul_left_comm] at hmod
      omega
  | succ a₁ ih =>
    cases a₂ with
    | zero =>
      simp only [natPair, Nat.pow_zero, Nat.one_mul, Nat.pow_succ] at h
      have hmod := congrArg (· % 2) h
      rw [Nat.mul_assoc, Nat.mul_left_comm] at hmod
      omega
    | succ a₂ =>
      simp only [natPair, Nat.pow_succ] at h
      have h2 : 2 ^ a₁ * (2 * b₁ + 1) * 2 = 2 ^ a₂ * (2 * b₂ + 1) * 2 := by
        simpa [Nat.mul_right_comm] using h
      have h' : 2 ^ a₁ * (2 * b₁ + 1) = 2 ^ a₂ * (2 * b₂ + 1) :=
        Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) h2
      obtain ⟨ha, hb⟩ := ih h'
      exact ⟨congrArg Nat.succ ha, hb⟩

def encodeTerm {n : ℕ} : PATerm n → ℕ
  | .var i => natPair 0 i.1
  | .zero => natPair 1 0
  | .succ t => natPair 2 (encodeTerm t)
  | .add t₁ t₂ => natPair 3 (natPair (encodeTerm t₁) (encodeTerm t₂))
  | .mul t₁ t₂ => natPair 4 (natPair (encodeTerm t₁) (encodeTerm t₂))

theorem encodeTerm_inj {n : ℕ} : {t₁ t₂ : PATerm n} → encodeTerm t₁ = encodeTerm t₂ → t₁ = t₂
  | .var _, .var _, h => congrArg PATerm.var (Fin.ext (natPair_inj h).2)
  | .zero, .zero, _ => rfl
  | .succ a, .succ b, h => congrArg PATerm.succ (encodeTerm_inj (natPair_inj h).2)
  | .add a b, .add c d, h => by
    obtain ⟨_, h2⟩ := natPair_inj h; obtain ⟨h1, h2⟩ := natPair_inj h2
    exact congrArg₂ PATerm.add (encodeTerm_inj h1) (encodeTerm_inj h2)
  | .mul a b, .mul c d, h => by
    obtain ⟨_, h2⟩ := natPair_inj h; obtain ⟨h1, h2⟩ := natPair_inj h2
    exact congrArg₂ PATerm.mul (encodeTerm_inj h1) (encodeTerm_inj h2)
  | .var _, .zero, h | .var _, .succ _, h | .var _, .add _ _, h | .var _, .mul _ _, h
  | .zero, .var _, h | .zero, .succ _, h | .zero, .add _ _, h | .zero, .mul _ _, h
  | .succ _, .var _, h | .succ _, .zero, h | .succ _, .add _ _, h | .succ _, .mul _ _, h
  | .add _ _, .var _, h | .add _ _, .zero, h | .add _ _, .succ _, h | .add _ _, .mul _ _, h
  | .mul _ _, .var _, h | .mul _ _, .zero, h | .mul _ _, .succ _, h | .mul _ _, .add _ _, h =>
    absurd (natPair_inj h).1 (by decide)

def encodePA : {n : ℕ} → PAForm n → ℕ
  | _, .eq t₁ t₂ => natPair 0 (natPair (encodeTerm t₁) (encodeTerm t₂))
  | _, .bot => natPair 1 0
  | _, .impl φ ψ => natPair 2 (natPair (encodePA φ) (encodePA ψ))
  | _, .all φ => natPair 3 (encodePA φ)

theorem encodePA_inj : {n : ℕ} → {φ₁ φ₂ : PAForm n} → encodePA φ₁ = encodePA φ₂ → φ₁ = φ₂
  | _, .eq a b, .eq c d, h => by
    obtain ⟨_, h2⟩ := natPair_inj h; obtain ⟨h1, h2⟩ := natPair_inj h2
    exact congrArg₂ PAForm.eq (encodeTerm_inj h1) (encodeTerm_inj h2)
  | _, .bot, .bot, _ => rfl
  | _, .impl a b, .impl c d, h => by
    obtain ⟨_, h2⟩ := natPair_inj h; obtain ⟨h1, h2⟩ := natPair_inj h2
    exact congrArg₂ PAForm.impl (encodePA_inj h1) (encodePA_inj h2)
  | _, .all a, .all b, h => by
    obtain ⟨_, h2⟩ := natPair_inj h; exact congrArg PAForm.all (encodePA_inj h2)
  | _, .eq _ _, .bot, h | _, .eq _ _, .impl _ _, h | _, .eq _ _, .all _, h
  | _, .bot, .eq _ _, h | _, .bot, .impl _ _, h | _, .bot, .all _, h
  | _, .impl _ _, .eq _ _, h | _, .impl _ _, .bot, h | _, .impl _ _, .all _, h
  | _, .all _, .eq _ _, h | _, .all _, .bot, h | _, .all _, .impl _ _, h =>
    absurd (natPair_inj h).1 (by decide)

def encodePos : {n : ℕ} → PosForm n → ℕ
  | _, .pa φ => natPair 0 (encodePA φ)
  | _, .recVar t => natPair 1 (encodeTerm t)
  | _, .and φ ψ => natPair 2 (natPair (encodePos φ) (encodePos ψ))
  | _, .or φ ψ => natPair 3 (natPair (encodePos φ) (encodePos ψ))
  | _, .impPA α ψ => natPair 4 (natPair (encodePA α) (encodePos ψ))
  | _, .all φ => natPair 5 (encodePos φ)
  | _, .ex φ => natPair 6 (encodePos φ)

theorem encodePos_inj : {n : ℕ} → {φ₁ φ₂ : PosForm n} → encodePos φ₁ = encodePos φ₂ → φ₁ = φ₂
  | _, .pa a, .pa b, h => congrArg PosForm.pa (encodePA_inj (natPair_inj h).2)
  | _, .recVar a, .recVar b, h => congrArg PosForm.recVar (encodeTerm_inj (natPair_inj h).2)
  | _, .and a b, .and c d, h => by
    obtain ⟨_, h2⟩ := natPair_inj h; obtain ⟨h1, h2⟩ := natPair_inj h2
    exact congrArg₂ PosForm.and (encodePos_inj h1) (encodePos_inj h2)
  | _, .or a b, .or c d, h => by
    obtain ⟨_, h2⟩ := natPair_inj h; obtain ⟨h1, h2⟩ := natPair_inj h2
    exact congrArg₂ PosForm.or (encodePos_inj h1) (encodePos_inj h2)
  | _, .impPA a b, .impPA c d, h => by
    obtain ⟨_, h2⟩ := natPair_inj h; obtain ⟨h1, h2⟩ := natPair_inj h2
    exact congrArg₂ PosForm.impPA (encodePA_inj h1) (encodePos_inj h2)
  | _, .all a, .all b, h => congrArg PosForm.all (encodePos_inj (natPair_inj h).2)
  | _, .ex a, .ex b, h => congrArg PosForm.ex (encodePos_inj (natPair_inj h).2)
  | _, .pa _, .recVar _, h | _, .pa _, .and _ _, h | _, .pa _, .or _ _, h
  | _, .pa _, .impPA _ _, h | _, .pa _, .all _, h | _, .pa _, .ex _, h
  | _, .recVar _, .pa _, h | _, .recVar _, .and _ _, h | _, .recVar _, .or _ _, h
  | _, .recVar _, .impPA _ _, h | _, .recVar _, .all _, h | _, .recVar _, .ex _, h
  | _, .and _ _, .pa _, h | _, .and _ _, .recVar _, h | _, .and _ _, .or _ _, h
  | _, .and _ _, .impPA _ _, h | _, .and _ _, .all _, h | _, .and _ _, .ex _, h
  | _, .or _ _, .pa _, h | _, .or _ _, .recVar _, h | _, .or _ _, .and _ _, h
  | _, .or _ _, .impPA _ _, h | _, .or _ _, .all _, h | _, .or _ _, .ex _, h
  | _, .impPA _ _, .pa _, h | _, .impPA _ _, .recVar _, h | _, .impPA _ _, .and _ _, h
  | _, .impPA _ _, .or _ _, h | _, .impPA _ _, .all _, h | _, .impPA _ _, .ex _, h
  | _, .all _, .pa _, h | _, .all _, .recVar _, h | _, .all _, .and _ _, h
  | _, .all _, .or _ _, h | _, .all _, .impPA _ _, h | _, .all _, .ex _, h
  | _, .ex _, .pa _, h | _, .ex _, .recVar _, h | _, .ex _, .and _ _, h
  | _, .ex _, .or _ _, h | _, .ex _, .impPA _ _, h | _, .ex _, .all _, h =>
    absurd (natPair_inj h).1 (by decide)

/-- Reserved predicate symbol `I_Φ : RPred .nat` for each positive operator `Φ : PosForm 1`. -/
def lfpAtom (Φ : PosForm 1) : RPred .nat := .atom (2 + encodePos Φ) .nat

/-! ## Part 5: Translating `PosForm` and `ID1Form` into `RPred`, plus minimal `MuProof` -/

/-- Translate a `PosForm n` given an unparameterized unary predicate `q : RPred .nat`. -/
def translatePos0 (q : RPred .nat) : {n : ℕ} → PosForm n → RPred (natVec n)
  | _, .pa α => translateForm α
  | _, .recVar t => relImg (translateTerm t) q
  | _, .and φ ψ => .and (translatePos0 q φ) (translatePos0 q ψ)
  | _, .or φ ψ => .or (translatePos0 q φ) (translatePos0 q ψ)
  | _, .impPA α ψ => .impl (translateForm α) (translatePos0 q ψ)
  | _, .all φ => .forallFst (translatePos0 q φ)
  | _, .ex φ => .existsFst (translatePos0 q φ)

/-- Closed unary operator application `Φ(q) : RPred .nat` for `Φ : PosForm 1`. -/
def applyPosOp (Φ : PosForm 1) (q : RPred .nat) : RPred .nat :=
  .pull (.pair (.constNat .nat 0) (.id .nat)) (translatePos0 q Φ)

/-- Translate an `ID1Form n` directly into `RPred (natVec n)`. -/
def translateID1 : {n : ℕ} → ID1Form n → RPred (natVec n)
  | _, .eq t₁ t₂ => relImg (pairRel (translateTerm t₁) (translateTerm t₂)) (.eq .nat)
  | n, .bot => .bot (natVec n)
  | _, .impl φ ψ => .impl (translateID1 φ) (translateID1 ψ)
  | _, .all φ => .forallFst (translateID1 φ)
  | _, .lfp Φ t => relImg (translateTerm t) (lfpAtom Φ)

/-- Minimal extension of `RelProof paTheory` with the two 1-variable least-fixed-point rules
`muClosed` (`Φ(I_Φ) ≤ I_Φ`) and `muInduct` (`Φ(q) ≤ q ⟹ I_Φ ≤ q`) for positive operators `Φ`. -/
inductive MuProof : {A : RType} → RPred A → RPred A → Type where
  | ofRel {A : RType} {p q : RPred A} : RelProof paTheory p q → MuProof p q
  | trans {A : RType} {p q r : RPred A} : MuProof p q → MuProof q r → MuProof p r
  | andIntro {A : RType} {r p q : RPred A} : MuProof r p → MuProof r q → MuProof r (.and p q)
  | orElim {A : RType} {p q r : RPred A} : MuProof p r → MuProof q r → MuProof (.or p q) r
  | implIntro {A : RType} {r p q : RPred A} : MuProof (.and r p) q → MuProof r (.impl p q)
  | implElim {A : RType} {r p q : RPred A} : MuProof r (.impl p q) → MuProof (.and r p) q
  | pullMono {A B : RType} (m : RMor A B) {p q : RPred B} :
      MuProof p q → MuProof (.pull m p) (.pull m q)
  | existsIntro {A B : RType} {p : RPred (.prod A B)} {q : RPred A} :
      MuProof p (.pull (.fst A B) q) → MuProof (.existsFst p) q
  | existsElim {A B : RType} {p : RPred (.prod A B)} {q : RPred A} :
      MuProof (.existsFst p) q → MuProof p (.pull (.fst A B) q)
  | forallIntro {A B : RType} {q : RPred A} {p : RPred (.prod A B)} :
      MuProof (.pull (.fst A B) q) p → MuProof q (.forallFst p)
  | forallElim {A B : RType} {q : RPred A} {p : RPred (.prod A B)} :
      MuProof q (.forallFst p) → MuProof (.pull (.fst A B) q) p
  /-- **Minimal repair rule 1 (`muClosed`):** `Φ(I_Φ) ≤ I_Φ`. -/
  | muClosed (Φ : PosForm 1) : MuProof (applyPosOp Φ (lfpAtom Φ)) (lfpAtom Φ)
  /-- **Minimal repair rule 2 (`muInduct`):** `Φ(q) ≤ q ⟹ I_Φ ≤ q` (1 variable `q`!). -/
  | muInduct (Φ : PosForm 1) {q : RPred .nat} :
      MuProof (applyPosOp Φ q) q → MuProof (lfpAtom Φ) q

/-- Standard `ID_1` environment in `Hstar.Observation.Completion`: extends `paEnv`
by interpreting `lfpAtom Φ` (`sym = 2 + encodePos Φ`) via `lfpClass`! -/
def id1Prop (sym : ℕ) : (A : RType) → A.Carrier → Prop
  | .nat => by
      classical
      exact if h : ∃ Φ : PosForm 1, sym = 2 + encodePos Φ then
        lfpProp (evalPosOp (Classical.choose h))
      else fun _ => False
  | A => paProp sym A

def id1Env : RelEnv where
  prop := id1Prop
  cls := fun sym A =>
    app (embed (classifyEnum A.testable)) (pureBoxes A.testable.toTestable (id1Prop sym A))
  valid := fun sym A => classifies_pureBoxes A.testable (id1Prop sym A)

theorem id1Env_lfpAtom_prop (Φ : PosForm 1) (k : ℕ) :
    (lfpAtom Φ).prop id1Env k ↔ lfpProp (evalPosOp Φ) k := by
  dsimp only [lfpAtom, RPred.prop, id1Env, id1Prop]
  have hex : ∃ Ψ : PosForm 1, 2 + encodePos Φ = 2 + encodePos Ψ := ⟨Φ, rfl⟩
  simp only [hex, ↓reduceDIte]
  have hEq : Classical.choose hex = Φ :=
    encodePos_inj (Nat.add_left_cancel (Classical.choose_spec hex).symm)
  rw [hEq]

theorem id1Env_lfpAtom_sem (Φ : PosForm 1) :
    (lfpAtom Φ).sem id1Env = lfpClass DiscreteTestable.nat (evalPosOp Φ) := by
  have hc1 := (lfpAtom Φ).classifies id1Env
  have hc2 := classifies_lfpClass DiscreteTestable.nat (evalPosOp Φ)
  have hEq : (lfpAtom Φ).prop id1Env = lfpProp (evalPosOp Φ) :=
    funext fun k => propext (id1Env_lfpAtom_prop Φ k)
  rw [hEq] at hc1
  exact hc1.unique hc2

theorem id1Env_paTerm_prop {n : ℕ} (t : PATerm n) (v : (natVec n).Carrier) (y : ℕ) :
    (translateTerm t).prop id1Env (v, y) ↔ evalTerm (vecToFin n v) t = y := by
  induction t generalizing y with
  | var i => simp [translateTerm, RPred.graph, RPred.prop, RMor.fn, RMor.prodL, projVar_fn, evalTerm]
  | zero => simp [translateTerm, RPred.graph, RPred.prop, RMor.fn, RMor.prodL, evalTerm]
  | succ t ih =>
    simp only [translateTerm, RPred.relComp, RPred.prop, RPred.graph, RMor.fn, RMor.compLeft,
      RMor.compRight, RMor.prodL, evalTerm]
    exact ⟨fun ⟨w, hw, hwy⟩ => by rw [(ih w).mp hw]; exact hwy,
      fun h => ⟨evalTerm (vecToFin n v) t, (ih _).mpr rfl, h⟩⟩
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [translateTerm, RPred.relComp, pairRel, addRel, RPred.prop, RMor.fn, RMor.compLeft,
      RMor.compRight, id1Env, id1Prop, paProp, addSym, ↓reduceIte, evalTerm]
    exact ⟨fun ⟨⟨w₁, w₂⟩, ⟨h1, h2⟩, hadd⟩ => by rw [(ih₁ w₁).mp h1, (ih₂ w₂).mp h2]; exact hadd,
      fun h => ⟨(evalTerm (vecToFin n v) t₁, evalTerm (vecToFin n v) t₂),
        ⟨(ih₁ _).mpr rfl, (ih₂ _).mpr rfl⟩, h⟩⟩
  | mul t₁ t₂ ih₁ ih₂ =>
    simp only [translateTerm, RPred.relComp, pairRel, mulRel, RPred.prop, RMor.fn, RMor.compLeft,
      RMor.compRight, id1Env, id1Prop, paProp, addSym, mulSym, show (1 : ℕ) ≠ 0 by decide,
      ↓reduceIte, evalTerm]
    exact ⟨fun ⟨⟨w₁, w₂⟩, ⟨h1, h2⟩, hmul⟩ => by rw [(ih₁ w₁).mp h1, (ih₂ w₂).mp h2]; exact hmul,
      fun h => ⟨(evalTerm (vecToFin n v) t₁, evalTerm (vecToFin n v) t₂),
        ⟨(ih₁ _).mpr rfl, (ih₂ _).mpr rfl⟩, h⟩⟩

theorem id1Env_paForm_prop : {n : ℕ} → (φ : PAForm n) → (v : (natVec n).Carrier) →
    (translateForm φ).prop id1Env v ↔ evalForm (vecToFin n v) φ
  | _, .eq t₁ t₂, v => by
    simp only [translateForm, relImg, pairRel, RPred.prop, RMor.fn, evalForm]
    constructor
    · rintro ⟨⟨y₁, y₂⟩, ⟨h1, h2⟩, heq⟩
      rw [(id1Env_paTerm_prop t₁ v y₁).mp h1, (id1Env_paTerm_prop t₂ v y₂).mp h2]; exact heq
    · intro h
      exact ⟨(evalTerm (vecToFin _ v) t₁, evalTerm (vecToFin _ v) t₂),
        ⟨(id1Env_paTerm_prop t₁ v _).mpr rfl, (id1Env_paTerm_prop t₂ v _).mpr rfl⟩, h⟩
  | _, .bot, _ => Iff.rfl
  | _, .impl φ ψ, v => imp_congr (id1Env_paForm_prop φ v) (id1Env_paForm_prop ψ v)
  | _, .all φ, v => forall_congr' fun k => id1Env_paForm_prop φ (v, k)

theorem id1Env_translatePos0_prop (q : RPred .nat) :
    {n : ℕ} → (φ : PosForm n) → (v : (natVec n).Carrier) →
    (translatePos0 q φ).prop id1Env v ↔ evalPos (q.prop id1Env) (vecToFin n v) φ
  | _, .pa α, v => id1Env_paForm_prop α v
  | _, .recVar t, v => by
    simp only [translatePos0, relImg, RPred.prop, RMor.fn, evalPos]
    constructor
    · rintro ⟨y, hy, hq⟩; rwa [(id1Env_paTerm_prop t v y).mp hy]
    · intro h; exact ⟨evalTerm (vecToFin _ v) t, (id1Env_paTerm_prop t v _).mpr rfl, h⟩
  | _, .and φ ψ, v =>
    and_congr (id1Env_translatePos0_prop q φ v) (id1Env_translatePos0_prop q ψ v)
  | _, .or φ ψ, v =>
    or_congr (id1Env_translatePos0_prop q φ v) (id1Env_translatePos0_prop q ψ v)
  | _, .impPA α ψ, v =>
    imp_congr (id1Env_paForm_prop α v) (id1Env_translatePos0_prop q ψ v)
  | _, .all φ, v => forall_congr' fun k => id1Env_translatePos0_prop q φ (v, k)
  | _, .ex φ, v => exists_congr fun k => id1Env_translatePos0_prop q φ (v, k)

theorem id1Env_applyPosOp_prop (Φ : PosForm 1) (q : RPred .nat) (x : ℕ) :
    (applyPosOp Φ q).prop id1Env x ↔ evalPosOp Φ (q.prop id1Env) x := by
  have h := id1Env_translatePos0_prop q Φ ((0 : ℕ), x)
  have hfin : vecToFin 1 ((0 : ℕ), x) = fun _ => x :=
    funext fun i => Fin.cases rfl (fun j => j.elim0) i
  rw [hfin] at h
  exact h

theorem id1Env_models_paTheory : RelModels id1Env paTheory := by
  intro e he
  simp only [paTheory, List.mem_append] at he
  rcases he with hpeano | hrest
  · exact peanoTheory_models id1Env e hpeano
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrest
    rcases hrest with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [← (RPred.classifies id1Env _).le_iff (RPred.classifies id1Env _)]; intro _ _; rfl
    · rw [← (RPred.classifies id1Env _).le_iff (RPred.classifies id1Env _)]; intro _ h; exact h
    · rw [← (RPred.classifies id1Env _).le_iff (RPred.classifies id1Env _)]; intro n h; exact Nat.succ_ne_zero n h
    · rw [← (RPred.classifies id1Env _).le_iff (RPred.classifies id1Env _)]; intro ⟨_, _⟩ h; exact Nat.succ.inj h
    · rw [← (RPred.classifies id1Env _).le_iff (RPred.classifies id1Env _)]; intro ⟨_, _⟩ h; exact h
    · rw [← (RPred.classifies id1Env _).le_iff (RPred.classifies id1Env _)]; intro ⟨_, _⟩ h; exact h
    · rw [← (RPred.classifies id1Env _).le_iff (RPred.classifies id1Env _)]
      intro ⟨⟨x, k⟩, z⟩ h; exact ⟨x + k, rfl, h⟩
    · rw [← (RPred.classifies id1Env _).le_iff (RPred.classifies id1Env _)]
      intro ⟨⟨x, k⟩, z⟩ ⟨w, hw, hz⟩
      dsimp only [RPred.prop, addRel, id1Env, id1Prop, paProp, paSuccCase, addSuccRHS,
        RPred.relComp, RPred.graph, RMor.fn, RMor.compLeft, RMor.compRight, RMor.prodL, addSym,
        Function.comp_apply] at hw hz ⊢
      simp only [↓reduceIte] at hw ⊢
      exact Eq.trans (congrArg Nat.succ hw) hz
    · rw [← (RPred.classifies id1Env _).le_iff (RPred.classifies id1Env _)]
      intro ⟨x, z⟩ h; have h' : x * 0 = z := h; exact h'.symm
    · rw [← (RPred.classifies id1Env _).le_iff (RPred.classifies id1Env _)]
      intro ⟨x, z⟩ h; change x * 0 = z; have h' : z = 0 := h; rw [Nat.mul_zero, h']
    · rw [← (RPred.classifies id1Env _).le_iff (RPred.classifies id1Env _)]
      intro ⟨⟨x, k⟩, z⟩ h
      simp only [RPred.prop, mulRel, id1Env, id1Prop, paProp, paSuccCase, RMor.fn, addSym, mulSym,
        show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Function.comp_apply] at h
      refine ⟨x * k, ?_, ?_⟩
      · simp only [RPred.prop, mulRel, id1Env, id1Prop, paProp, RMor.compLeft, RMor.fn, addSym,
          mulSym, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Function.comp_apply]
      · simp only [RPred.prop, addRel, id1Env, id1Prop, paProp, RMor.fn, addSym, ↓reduceIte,
          Function.comp_apply]
        simpa [Nat.mul_succ] using h
    · rw [← (RPred.classifies id1Env _).le_iff (RPred.classifies id1Env _)]
      intro ⟨⟨x, k⟩, z⟩ ⟨w, hw, hz⟩
      change x * (k + 1) = z; have hw' : x * k = w := hw; have hz' : w + x = z := hz
      rw [Nat.mul_succ, hw', hz']

/-- **Soundness of `MuProof` in `Hstar.Observation.Completion`:**
every `MuProof p q` validates `p.sem id1Env ≤ q.sem id1Env` in `Completion` via `lfpClass`. -/
theorem MuProof.sound {A : RType} {p q : RPred A} (d : MuProof p q) :
    p.sem id1Env ≤ q.sem id1Env := by
  induction d with
  | ofRel d => exact d.sound id1Env_models_paTheory
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | andIntro _ _ ih₁ ih₂ =>
    rename_i A r p q _ _
    have h1 := ((r.classifies id1Env).le_iff (p.classifies id1Env)).mpr ih₁
    have h2 := ((r.classifies id1Env).le_iff (q.classifies id1Env)).mpr ih₂
    exact ((r.classifies id1Env).le_iff ((p.classifies id1Env).and (q.classifies id1Env))).mp
      fun x hx => ⟨h1 x hx, h2 x hx⟩
  | orElim _ _ ih₁ ih₂ => exact sup_le ih₁ ih₂
  | implIntro _ ih =>
    rename_i A r p q _
    exact (and_impl_adjunction (r.classifies id1Env) (p.classifies id1Env) (q.classifies id1Env)).mp ih
  | implElim _ ih =>
    rename_i A r p q _
    exact (and_impl_adjunction (r.classifies id1Env) (p.classifies id1Env) (q.classifies id1Env)).mpr ih
  | pullMono m _ ih =>
    rename_i A B p q _
    have h := ((p.classifies id1Env).le_iff (q.classifies id1Env)).mpr ih
    exact ((classifies_pullback (p.classifies id1Env) m.sem_encode).le_iff
      (classifies_pullback (q.classifies id1Env) m.sem_encode)).mp fun x hx => h (m.fn x) hx
  | existsIntro _ ih =>
    rename_i A B p q _
    exact (existsFst_pullFst_adj (p.classifies id1Env) (q.classifies id1Env)).mpr ih
  | existsElim _ ih =>
    rename_i A B p q _
    exact (existsFst_pullFst_adj (p.classifies id1Env) (q.classifies id1Env)).mp ih
  | forallIntro _ ih =>
    rename_i A B q p _
    exact (pullFst_forallFst_adj (p.classifies id1Env) (q.classifies id1Env)).mp ih
  | forallElim _ ih =>
    rename_i A B q p _
    exact (pullFst_forallFst_adj (p.classifies id1Env) (q.classifies id1Env)).mpr ih
  | muClosed Φ =>
    rw [id1Env_lfpAtom_sem Φ]
    have hc := (applyPosOp Φ (lfpAtom Φ)).classifies id1Env
    have hEq : (applyPosOp Φ (lfpAtom Φ)).prop id1Env = evalPosOp Φ (lfpProp (evalPosOp Φ)) := by
      funext x
      rw [id1Env_applyPosOp_prop Φ (lfpAtom Φ) x]
      exact propext ⟨evalPos_mono (fun m hm => (id1Env_lfpAtom_prop Φ m).mp hm) _ _,
        evalPos_mono (fun m hm => (id1Env_lfpAtom_prop Φ m).mpr hm) _ _⟩
    rw [hEq] at hc
    exact lfpClass_closed (evalPosOp_monotone Φ) hc
  | muInduct Φ _ ih =>
    rename_i q _
    rw [id1Env_lfpAtom_sem Φ]
    have hc := (applyPosOp Φ q).classifies id1Env
    rw [show (applyPosOp Φ q).prop id1Env = evalPosOp Φ (q.prop id1Env) from
      funext fun x => propext (id1Env_applyPosOp_prop Φ q x)] at hc
    exact lfpClass_induct (q.classifies id1Env) hc ih

/-! ## Part 6: Substitution and positive monotonicity inside `RelProof paTheory` / `MuProof` -/

/-- Exact substitution theorem for `ID1Form` inside `RelProof paTheory` (reusing `PeanoInterpretation`!). -/
def translateID1Subst : {m n : ℕ} → (σ : Fin m → PATerm n) → (φ : ID1Form m) →
    RelEquiv paTheory (translateID1 (substID1 σ φ))
      (relImg (translateSubst σ) (translateID1 φ))
  | _, _, σ, .eq t₁ t₂ =>
    .trans (relImgCongr (pairRelCongr (translateTermSubst σ t₁) (translateTermSubst σ t₂)) (.refl _))
      (.trans (relImgCongr (relCompPairRel (translateSubstIsFun σ) _ _).symm (.refl _))
        (relImgComp (translateSubst σ) (pairRel (translateTerm t₁) (translateTerm t₂)) (.eq .nat)).symm)
  | _, _, σ, .bot => (relImgBot (translateSubst σ)).symm
  | _, _, σ, .impl φ ψ =>
    .trans ((translateID1Subst σ φ).implCongr (translateID1Subst σ ψ))
      (relImgImpl (translateSubstIsFun σ) (translateID1 φ) (translateID1 ψ)).symm
  | _, _, σ, .all φ =>
    .trans (.forallCongr (.trans (translateID1Subst (liftSubst σ) φ)
        (relImgCongr (translateSubstLiftSubst σ) (.refl _))))
      (relImgForall (translateSubstIsFun σ) (translateID1 φ)).symm
  | _, _, σ, .lfp Φ t =>
    .trans (relImgCongr (translateTermSubst σ t) (.refl _))
      (relImgComp (translateSubst σ) (translateTerm t) (lfpAtom Φ)).symm

theorem translateID1_idSubst {n : ℕ} (φ : ID1Form n) :
    substID1 (idSubst n) φ = φ := by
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
  | eq t₁ t₂ => exact congrArg₂ ID1Form.eq (hterm t₁) (hterm t₂)
  | bot => rfl
  | impl _ _ ih₁ ih₂ => exact congrArg₂ ID1Form.impl ih₁ ih₂
  | all _ ih => rw [substID1, hlift, ih]
  | lfp Φ t => exact congrArg (ID1Form.lfp Φ) (hterm t)

def pullZeroDummyID1 {n : ℕ} (φ : ID1Form n) :
    RelEquiv paTheory (.pull (zeroDummy n) (translateID1 φ)) (translateID1 φ) :=
  .trans (relImgGraph (zeroDummy n) (translateID1 φ)).symm
    (.trans (relImgCongr (translateSubstIdSubstEq n).symm (.refl _))
      ((translateID1Subst (idSubst n) φ).symm.trans (by rw [translateID1_idSubst φ]; exact .refl _)))

/-- Single-variable substitution for `ID1Form` inside `RelProof paTheory`. -/
def translateID1Subst0 {n : ℕ} (t : PATerm n) (φ : ID1Form (n + 1)) :
    RelEquiv paTheory (translateID1 (substID1Zero t φ))
      (.existsFst (.and (translateTerm t) (translateID1 φ))) := by
  let e1 : RelEquiv paTheory (translateID1 (substID1Zero t φ))
      (relImg (pairRel (.graph (zeroDummy n)) (translateTerm t)) (translateID1 φ)) :=
    .trans (translateID1Subst (subst0 t) φ)
      (relImgCongr (pairRelCongr (translateSubstIdSubstEq n) (.refl _)) (.refl _))
  let f := zeroDummy n
  let R := translateTerm t
  let P := translateID1 φ
  let A := natVec n
  let e2 : RelEquiv paTheory (relImg (pairRel (.graph f) R) P)
      (.existsFst (.and R (.pull (zeroDummy (n + 1)) P))) := by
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
  exact .trans e1 (.trans e2 (.existsCongr (.andCongr (.refl _) (pullZeroDummyID1 φ))))

def translateID1Wk {n : ℕ} (φ : ID1Form n) :
    RelEquiv paTheory (translateID1 (wkID1 φ))
      (.pull (.fst (natVec n) .nat) (translateID1 φ)) :=
  have h1 : RelEquiv paTheory (translateSubst (wkSubst n))
      (.pull (.prodL (.fst (natVec n) .nat)) (.graph (zeroDummy n))) :=
    .trans (translateSubstWk (idSubst n)) ((translateSubstIdSubstEq n).pullCongr _)
  have h2 : RelEquiv paTheory (translateSubst (wkSubst n))
      (.graph (.comp (zeroDummy n) (.fst (natVec n) .nat))) :=
    .trans h1 (.trans (relCompGraphPullL (.fst (natVec n) .nat) (.graph (zeroDummy n))).symm
      (relCompGraphComp (.fst (natVec n) .nat) (zeroDummy n)))
  .trans (translateID1Subst (wkSubst n) φ)
    (.trans (relImgCongr h2 (.refl _))
      (.trans (relImgGraph (.comp (zeroDummy n) (.fst (natVec n) .nat)) (translateID1 φ))
        (.trans (pullCompEquiv (.fst (natVec n) .nat) (zeroDummy n) (translateID1 φ)).symm
          ((pullZeroDummyID1 φ).pullCongr (.fst (natVec n) .nat)))))

def pairGraphEquiv {A B C : RType} (f : RMor A B) (g : RMor A C) :
    RelEquiv paTheory (pairRel (.graph f) (.graph g)) (.graph (.pair f g)) := by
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
      .trans (eqCongrOn (.fst B C) (.comp (.pair f g) (.fst A (.prod B C))) (.snd A (.prod B C)))
        (.pullMorEq (.pairCongr
          (.trans (.symm (.compAssoc _ _ _)) (.compCongr (.fstPair f g) (.refl _))) (.refl _)) (.eq B))
    let dSnd : RelProof paTheory (.pull (.prodL (.pair f g)) (.eq (.prod B C))) (.pull mR (.eq C)) :=
      .trans (eqCongrOn (.snd B C) (.comp (.pair f g) (.fst A (.prod B C))) (.snd A (.prod B C)))
        (.pullMorEq (.pairCongr
          (.trans (.symm (.compAssoc _ _ _)) (.compCongr (.sndPair f g) (.refl _))) (.refl _)) (.eq C))
    exact .andIntro
      (.trans dFst (.trans (.pullMorEq h1.symm (.eq B)) (.pullCompR _ (.prodL f) (.eq B))))
      (.trans dSnd (.trans (.pullMorEq h2.symm (.eq C)) (.pullCompR _ (.prodL g) (.eq C))))

def translateID1SuccVar0 {n : ℕ} (φ : ID1Form (n + 1)) :
    RelEquiv paTheory (translateID1 (substID1 (succVar0 n) φ))
      (.pull (.prodR .succ) (translateID1 φ)) := by
  have hL : RelEquiv paTheory (translateSubst (fun i : Fin n => (succVar0 n) i.succ))
      (.graph (.comp (zeroDummy n) (.fst (natVec n) .nat))) :=
    .trans (translateSubstWk (idSubst n))
      (.trans ((translateSubstIdSubstEq n).pullCongr _)
        (.trans (relCompGraphPullL (.fst (natVec n) .nat) (.graph (zeroDummy n))).symm
          (relCompGraphComp (.fst (natVec n) .nat) (zeroDummy n))))
  have hR : RelEquiv paTheory (translateTerm ((succVar0 n) 0))
      (.graph (.comp .succ (.snd (natVec n) .nat))) :=
    relCompGraphComp (.snd (natVec n) .nat) .succ
  have hMor : MorEq (.pair (.comp (zeroDummy n) (.fst (natVec n) .nat)) (.comp .succ (.snd (natVec n) .nat)))
      (.comp (zeroDummy (n + 1)) (.prodR .succ)) :=
    .symm (.trans (.pairComp _ _ (.prodR .succ))
      (.pairCongr
        (.trans (.compAssoc _ _ _) (.compCongr (.refl _) (.fstProdR .succ)))
        (.sndProdR .succ)))
  exact .trans (translateID1Subst (succVar0 n) φ)
    (.trans (relImgCongr (.trans (pairRelCongr hL hR) (pairGraphEquiv _ _)) (.refl _))
      (.trans (relImgGraph _ (translateID1 φ))
        (.trans (pullMorEqEquiv hMor (translateID1 φ))
          (.trans (pullCompEquiv (.prodR .succ) (zeroDummy (n + 1)) (translateID1 φ)).symm
            ((pullZeroDummyID1 φ).pullCongr (.prodR .succ))))))

/-! ### Classical connective equivalences in `RelProof paTheory` for `ID1Form.and/or/ex` -/

def id1AndEquiv {n : ℕ} (φ ψ : ID1Form n) :
    RelEquiv paTheory (translateID1 (.and φ ψ)) (.and (translateID1 φ) (translateID1 ψ)) where
  mp :=
    let P := translateID1 φ
    let Q := translateID1 ψ
    let N := RPred.impl (.impl P (.impl Q (.bot _))) (.bot _)
    have hP : RelProof paTheory N P :=
      .trans
        (.implIntro
          (.trans
            (.andIntro (.andElimL N (.impl P (.bot _)))
              (.implIntro (.implIntro (.trans (.andIntro (.trans (.andElimL _ Q) (.trans (.andElimL _ P) (.andElimR N _)))
                (.trans (.andElimL _ Q) (.andElimR _ P))) (.mp P (.bot _))))))
            (.mp (.impl P (.impl Q (.bot _))) (.bot _))))
        (.dne P)
    have hQ : RelProof paTheory N Q :=
      .trans
        (.implIntro
          (.trans
            (.andIntro (.andElimL N (.impl Q (.bot _)))
              (.implIntro (.implIntro (.trans (.andIntro (.trans (.andElimL _ Q) (.trans (.andElimL _ P) (.andElimR N _)))
                (.andElimR _ Q)) (.mp Q (.bot _))))))
            (.mp (.impl P (.impl Q (.bot _))) (.bot _))))
        (.dne Q)
    .andIntro hP hQ
  mpr :=
    let P := translateID1 φ
    let Q := translateID1 ψ
    .implIntro
      (.trans
        (.andIntro
          (.trans (.andIntro (.andElimR _ _) (.trans (.andElimL _ _) (.andElimL P Q)))
            (.mp P (.impl Q (.bot _))))
          (.trans (.andElimL _ _) (.andElimR P Q)))
        (.mp Q (.bot _)))

def id1OrEquiv {n : ℕ} (φ ψ : ID1Form n) :
    RelEquiv paTheory (translateID1 (.or φ ψ)) (.or (translateID1 φ) (translateID1 ψ)) where
  mp :=
    let P := translateID1 φ
    let Q := translateID1 ψ
    let D := RPred.impl (.impl P (.bot _)) Q
    -- Classical `((P → ⊥) → Q) ≤ P ∨ Q`: by `dne`, assume `(P ∨ Q) → ⊥`, derive `P → ⊥`, hence `Q`, hence `⊥`!
    let dNotP : RelProof paTheory (.and D (.impl (.or P Q) (.bot _))) (.impl P (.bot _)) :=
      .implIntro
        (.trans (.andIntro (.trans (.andElimL _ P) (.andElimR D _))
          (.trans (.andElimR _ P) (.orIntroL P Q))) (.mp (.or P Q) (.bot _)))
    let dQ : RelProof paTheory (.and D (.impl (.or P Q) (.bot _))) Q :=
      .trans (.andIntro (.andElimL D _) dNotP) (.mp (.impl P (.bot _)) Q)
    .trans (.implIntro (.trans (.andIntro (.andElimR D _) (.trans dQ (.orIntroR P Q))) (.mp (.or P Q) (.bot _))))
      (.dne (.or P Q))
  mpr :=
    let P := translateID1 φ
    let Q := translateID1 ψ
    .orElim
      (.implIntro (.trans (.andComm P (.impl P (.bot _))) (.trans (.mp P (.bot _)) (.botElim Q))))
      (.implIntro (.andElimL Q (.impl P (.bot _))))

def id1ExEquiv {n : ℕ} (φ : ID1Form (n + 1)) :
    RelEquiv paTheory (translateID1 (.ex φ)) (.existsFst (translateID1 φ)) where
  mp :=
    let P := translateID1 φ
    let E := RPred.existsFst P
    let N := RPred.impl (.forallFst (.impl P (.bot _))) (.bot _)
    -- Assume `¬ E`, deduce `∀ (P → ⊥)` via `existsUnit`, contradict `N`!
    let dAll : RelProof paTheory (.and N (.impl E (.bot _))) (.forallFst (.impl P (.bot _))) :=
      .forallIntro (.implIntro
        (.trans
          (.andIntro
            (.trans (.andElimL _ P) (.pullMono (.fst (natVec n) .nat) (.andElimR N _)))
            (.trans (.andElimR _ P) (.existsUnit P)))
          (.trans (.pullAndL (.fst (natVec n) .nat) (.impl E (.bot _)) E)
            (.trans (.pullMono (.fst (natVec n) .nat) (.mp E (.bot _)))
              (.pullBotL (.fst (natVec n) .nat))))))
    .trans (.implIntro (.trans (.andIntro (.andElimL N _) dAll) (.mp _ (.bot _)))) (.dne E)
  mpr :=
    let P := translateID1 φ
    .implIntro
      (.trans (existsAndL P (.forallFst (.impl P (.bot _)))).mp
        (.existsIntro
          (.trans
            (.andIntro (.trans (.andElimR P _) (.forallCounit (.impl P (.bot _)))) (.andElimL P _))
            (.trans (.mp P (.bot _)) (.botElim _)))))

/-! ### Linking `instPos` to `translatePos0` and deriving parameterized `ID_1` induction -/

/-- Projection from `natVec (m + k)` to the `m` parameter coordinates `natVec m`. -/
def dropTop (m : ℕ) : (k : ℕ) → RMor (natVec (m + k)) (natVec m)
  | 0 => .id (natVec m)
  | k + 1 => .comp (dropTop m k) (.fst (natVec (m + k)) .nat)

/-- Projection from `natVec (m + k)` to the `k` inner coordinates `natVec k` (with dummy `0` at base). -/
def takeTop (m : ℕ) : (k : ℕ) → RMor (natVec (m + k)) (natVec k)
  | 0 => .constNat (natVec m) 0
  | k + 1 => .pair (.comp (takeTop m k) (.fst (natVec (m + k)) .nat)) (.snd (natVec (m + k)) .nat)

theorem dropTop_fn (m : ℕ) : (k : ℕ) → (v : (natVec (m + k)).Carrier) → (i : Fin m) →
    vecToFin m ((dropTop m k).fn v) i = vecToFin (m + k) v ⟨i.1 + k, by omega⟩
  | 0, _, _ => rfl
  | k + 1, (v, _), i => dropTop_fn m k v i

theorem takeTop_fn (m : ℕ) : (k : ℕ) → (v : (natVec (m + k)).Carrier) → (i : Fin k) →
    vecToFin k ((takeTop m k).fn v) i = vecToFin (m + k) v ⟨i.1, by omega⟩
  | 0, _, i => i.elim0
  | k + 1, (v, _), i => by
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j; exact takeTop_fn m k v j

def projVarTakeTop (m : ℕ) : (k : ℕ) → (i : Fin k) →
    MorEq (.comp (projVar k i) (takeTop m k)) (projVar (m + k) ⟨i.1, by omega⟩)
  | 0, i => i.elim0
  | k + 1, i => by
    refine Fin.cases ?_ ?_ i
    · exact .sndPair _ _
    · intro j
      exact .trans (.compAssoc (projVar k j) (.fst (natVec k) .nat) (takeTop m (k + 1)))
        (.trans (.compCongr (.refl (projVar k j)) (.fstPair _ _))
          (.trans (.symm (.compAssoc (projVar k j) (takeTop m k) (.fst (natVec (m + k)) .nat)))
            (.compCongr (projVarTakeTop m k j) (.refl _))))

def projVarDropTop (m : ℕ) : (k : ℕ) → (i : Fin m) →
    MorEq (.comp (projVar m i) (dropTop m k)) (projVar (m + k) ⟨i.1 + k, by omega⟩)
  | 0, _ => .compIdR _
  | k + 1, i =>
    .trans (.symm (.compAssoc (projVar m i) (dropTop m k) (.fst (natVec (m + k)) .nat)))
      (.compCongr (projVarDropTop m k i) (.refl _))

/-- Shifting a term `shiftTerm m t` corresponds to pulling back `translateTerm t` along `takeTop m k`. -/
def translateTermShift (m : ℕ) : {k : ℕ} → (t : PATerm k) →
    RelEquiv paTheory (translateTerm (shiftTerm m t))
      (.pull (.prodL (takeTop m k)) (translateTerm t))
  | k, .var i =>
    .trans
      (pullMorEqEquiv (.pairCongr (.compCongr (projVarTakeTop m k i).symm (.refl _)) (.refl _)) (.eq .nat))
      (.trans (relCompGraphComp (takeTop m k) (projVar k i)).symm
        (relCompGraphPullL (takeTop m k) (.graph (projVar k i))))
  | k, .zero =>
    have h : MorEq (.comp (.constNat (natVec k) 0) (takeTop m k)) (.constNat (natVec (m + k)) 0) :=
      .constComp 0 _
    have hG : MorEq (.comp (.prodL (.constNat (natVec k) 0)) (.prodL (takeTop m k)))
        (.prodL (.constNat (natVec (m + k)) 0)) :=
      .trans (.prodLComp _ _) (.pairCongr (.compCongr h (.refl _)) (.refl _))
    ⟨.trans (.pullMorEq hG.symm (.eq .nat)) (.pullCompR (.prodL (takeTop m k)) _ (.eq .nat)),
     .trans (.pullCompL (.prodL (takeTop m k)) _ (.eq .nat)) (.pullMorEq hG (.eq .nat))⟩
  | k, .succ t =>
    .trans (relCompCongr (translateTermShift m t) (.refl _))
      (.trans (relCompCongr (relCompGraphPullL (takeTop m k) (translateTerm t)).symm (.refl _))
        (.trans (Peano.relCompAssoc (.graph (takeTop m k)) (translateTerm t) (.graph .succ))
          (relCompGraphPullL (takeTop m k) _)))
  | k, .add t₁ t₂ =>
    .trans (relCompCongr (pairRelCongr (translateTermShift m t₁) (translateTermShift m t₂)) (.refl _))
      (.trans (relCompCongr (pairRelCongr
          (relCompGraphPullL (takeTop m k) (translateTerm t₁)).symm
          (relCompGraphPullL (takeTop m k) (translateTerm t₂)).symm) (.refl _))
        (.trans (relCompCongr (relCompPairRel (IsFunRel.graph (takeTop m k)) _ _).symm (.refl _))
          (.trans (Peano.relCompAssoc (.graph (takeTop m k)) _ addRel)
            (relCompGraphPullL (takeTop m k) _))))
  | k, .mul t₁ t₂ =>
    .trans (relCompCongr (pairRelCongr (translateTermShift m t₁) (translateTermShift m t₂)) (.refl _))
      (.trans (relCompCongr (pairRelCongr
          (relCompGraphPullL (takeTop m k) (translateTerm t₁)).symm
          (relCompGraphPullL (takeTop m k) (translateTerm t₂)).symm) (.refl _))
        (.trans (relCompCongr (relCompPairRel (IsFunRel.graph (takeTop m k)) _ _).symm (.refl _))
          (.trans (Peano.relCompAssoc (.graph (takeTop m k)) _ mulRel)
            (relCompGraphPullL (takeTop m k) _))))

theorem translateID1_paToID1 : {n : ℕ} → (φ : PAForm n) →
    translateID1 (paToID1 φ) = translateForm φ
  | _, .eq _ _ => rfl
  | _, .bot => rfl
  | _, .impl φ ψ => by simp [paToID1, translateID1, translateForm, translateID1_paToID1 φ, translateID1_paToID1 ψ]
  | _, .all φ => by simp [paToID1, translateID1, translateForm, translateID1_paToID1 φ]

/-- Shifting a `PAForm k` by `m` corresponds to pulling back along `takeTop m k`. -/
def translateFormShift (m : ℕ) : {k : ℕ} → (φ : PAForm k) →
    RelEquiv paTheory (translateForm (shiftPA m φ)) (.pull (takeTop m k) (translateForm φ)) := by
  intro k φ
  have hSub : ∀ j : ℕ, RelEquiv paTheory
      (translateSubst (fun i : Fin j => (PATerm.var ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_left j m)⟩ : PATerm (m + j))))
      (.graph (.comp (zeroDummy j) (takeTop m j))) := by
    intro j
    induction j with
    | zero =>
      have h : MorEq (.comp (.constNat .nat 0) (takeTop m 0)) (.constNat (natVec m) 0) :=
        .constComp 0 _
      exact pullMorEqEquiv (.pairCongr (.compCongr h.symm (.refl _)) (.refl _)) (.eq .nat)
    | succ j ih =>
      have hWk : RelEquiv paTheory
          (translateSubst (fun i : Fin j => (PATerm.var ⟨i.1 + 1, by have := i.2; change i.1 + 1 < m + j + 1; omega⟩ : PATerm (m + (j + 1)))))
          (.pull (.prodL (.fst (natVec (m + j)) .nat))
            (translateSubst (fun i : Fin j => (PATerm.var ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_left j m)⟩ : PATerm (m + j))))) :=
        translateSubstWk (fun i : Fin j => .var ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_left j m)⟩)
      have hL : RelEquiv paTheory
          (translateSubst (fun i : Fin j => (PATerm.var ⟨i.1 + 1, by have := i.2; change i.1 + 1 < m + j + 1; omega⟩ : PATerm (m + (j + 1)))))
          (.graph (.comp (.comp (zeroDummy j) (takeTop m j)) (.fst (natVec (m + j)) .nat))) :=
        .trans hWk
          (.trans (ih.pullCongr _)
            (.trans (relCompGraphPullL (.fst (natVec (m + j)) .nat) _).symm
              (relCompGraphComp (.fst (natVec (m + j)) .nat) _)))
      have hPair : MorEq (.pair (.comp (.comp (zeroDummy j) (takeTop m j)) (.fst (natVec (m + j)) .nat))
          (.snd (natVec (m + j)) .nat)) (.comp (zeroDummy (j + 1)) (takeTop m (j + 1))) :=
        .symm (.trans (.pairComp _ _ (takeTop m (j + 1)))
          (.pairCongr
            (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.symm (.compAssoc _ _ _))))
            (.sndPair _ _)))
      exact .trans (pairRelCongr hL (.refl _))
        (.trans (pairGraphEquiv _ _)
          (pullMorEqEquiv (.pairCongr (.compCongr hPair (.refl _)) (.refl _)) (.eq _)))
  exact .trans (translateFormSubst _ φ)
    (.trans (relImgCongr (hSub k) (.refl _))
      (.trans (relImgGraph _ (translateForm φ))
        (.trans (pullCompEquiv (takeTop m k) (zeroDummy k) (translateForm φ)).symm
          ((pullZeroDummyForm φ).pullCongr (takeTop m k)))))

/-- Helper: `translateSubst (fun j : Fin m => .var ⟨j.1 + k, _⟩) ↔ graph (zeroDummy m ∘ dropTop m k)`. -/
def translateSubstDropTop (m k : ℕ) :
    RelEquiv paTheory
      (translateSubst (fun j : Fin m => (PATerm.var ⟨j.1 + k, by omega⟩ : PATerm (m + k))))
      (.graph (.comp (zeroDummy m) (dropTop m k))) := by
  induction m generalizing k with
  | zero =>
    have h : MorEq (.comp (.constNat .nat 0) (dropTop 0 k)) (.constNat (natVec (0 + k)) 0) :=
      .constComp 0 _
    exact pullMorEqEquiv (.pairCongr (.compCongr h.symm (.refl _)) (.refl _)) (.eq .nat)
  | succ m ih =>
    -- Split `m + 1`: index `0` is `var ⟨0 + k, _⟩` = `snd (natVec m) .nat ∘ dropTop (m + 1) k`!
    -- Indices `j + 1` are `var ⟨j + 1 + k, _⟩`!
    have h0 : MorEq (projVar (m + 1 + k) ⟨0 + k, by omega⟩)
        (.comp (.snd (natVec m) .nat) (dropTop (m + 1) k)) :=
      (projVarDropTop (m + 1) k 0).symm
    have hTail : RelEquiv paTheory
        (translateSubst (fun j : Fin m => (PATerm.var ⟨j.1 + 1 + k, by omega⟩ : PATerm (m + 1 + k))))
        (.graph (.comp (.comp (zeroDummy m) (.fst (natVec m) .nat)) (dropTop (m + 1) k))) := by
      clear ih h0
      induction k with
      | zero =>
        have h1 : RelEquiv paTheory
            (translateSubst (fun j : Fin m => (PATerm.var ⟨j.1 + 1, by omega⟩ : PATerm (m + 1))))
            (.graph (.comp (zeroDummy m) (.fst (natVec m) .nat))) :=
          .trans (translateSubstWk (idSubst m))
            (.trans ((translateSubstIdSubstEq m).pullCongr _)
              (.trans (relCompGraphPullL (.fst (natVec m) .nat) _).symm
                (relCompGraphComp (.fst (natVec m) .nat) (zeroDummy m))))
        exact .trans h1 (pullMorEqEquiv (.pairCongr (.compCongr (.symm (.compIdR _)) (.refl _)) (.refl _)) (.eq _))
      | succ k ihk =>
        have hWk : RelEquiv paTheory
            (translateSubst (fun j : Fin m => (PATerm.var ⟨j.1 + 1 + (k + 1), by have := j.2; change j.1 + 1 + (k + 1) < m + 1 + k + 1; omega⟩ : PATerm (m + 1 + (k + 1)))))
            (.pull (.prodL (.fst (natVec (m + 1 + k)) .nat))
              (translateSubst (fun j : Fin m => (PATerm.var ⟨j.1 + 1 + k, by have := j.2; change j.1 + 1 + k < m + 1 + k; omega⟩ : PATerm (m + 1 + k))))) :=
          translateSubstWk (fun j : Fin m => .var ⟨j.1 + 1 + k, by have := j.2; change j.1 + 1 + k < m + 1 + k; omega⟩)
        exact .trans hWk
          (.trans (ihk.pullCongr _)
            (.trans (relCompGraphPullL (.fst (natVec (m + 1 + k)) .nat) _).symm
              (.trans (relCompGraphComp (.fst (natVec (m + 1 + k)) .nat) _)
                (pullMorEqEquiv (.pairCongr (.compCongr (.compAssoc _ _ _) (.refl _)) (.refl _)) (.eq _)))))
    have hPair : MorEq (.pair (.comp (.comp (zeroDummy m) (.fst (natVec m) .nat)) (dropTop (m + 1) k))
        (.comp (.snd (natVec m) .nat) (dropTop (m + 1) k)))
        (.comp (zeroDummy (m + 1)) (dropTop (m + 1) k)) :=
      .symm (.pairComp _ _ (dropTop (m + 1) k))
    exact .trans
      (pairRelCongr hTail (pullMorEqEquiv (.pairCongr (.compCongr h0 (.refl _)) (.refl _)) (.eq .nat)))
      (.trans (pairGraphEquiv _ _)
        (pullMorEqEquiv (.pairCongr (.compCongr hPair (.refl _)) (.refl _)) (.eq _)))

/-- **Key monotonicity bridge for parameterized `ID_1` induction:**
given `H : RPred (natVec m)`, `q : RPred .nat`, `Q : ID1Form (m + 1)` such that
`H(v) ∧ q(y) ⊢ Q(v, y)` (on `natVec m × Nat`), for EVERY `k` and `φ : PosForm k`,
`H(dropTop m k) ∧ (translatePos0 q φ)(takeTop m k) ⊢ translateID1 (instPosAux Q φ)`!! -/
def instPosAuxOfPos {m : ℕ} {H : RPred (natVec m)} {q : RPred .nat} {Q : ID1Form (m + 1)}
    (hQ : RelProof paTheory (.and (.pull (.fst (natVec m) .nat) H) (.pull (.snd (natVec m) .nat) q))
      (translateID1 Q)) :
    {k : ℕ} → (φ : PosForm k) →
    RelProof paTheory
      (.and (.pull (dropTop m k) H) (.pull (takeTop m k) (translatePos0 q φ)))
      (translateID1 (instPosAux Q φ))
  | k, .pa α =>
    .trans (.andElimR _ _)
      (.trans (translateFormShift m α).mpr
        (by dsimp only [instPosAux]; rw [translateID1_paToID1]; exact .refl _))
  | k, .recVar t => by
    -- We have `H(dropTop m k)` and `∃ y, translateTerm t (takeTop m k, y) ∧ q(y)`.
    -- We want `translateID1 (substID1 (paramSubst m k (shiftTerm m t)) Q)`
    -- `↔ relImg (pairRel (graph (zeroDummy m ∘ dropTop m k)) (translateTerm (shiftTerm m t))) (translateID1 Q)`.
    -- Witness `(zeroDummy m (dropTop m k), y)`! From `hQ`, `H(dropTop m k) ∧ q(y) ⊢ Q(dropTop m k, y) ↔ Q(zeroDummy m (dropTop m k), y)`!
    let A := natVec (m + k)
    let R := translateTerm (shiftTerm m t)
    let f := RMor.comp (zeroDummy m) (dropTop m k)
    let eSub : RelEquiv paTheory (translateID1 (substID1 (paramSubst m k (shiftTerm m t)) Q))
        (relImg (pairRel (.graph f) R) (translateID1 Q)) :=
      .trans (translateID1Subst (paramSubst m k (shiftTerm m t)) Q)
        (relImgCongr (pairRelCongr (translateSubstDropTop m k) (.refl _)) (.refl _))
    let step1 : RelProof paTheory
        (.and (.pull (dropTop m k) H) (.pull (takeTop m k) (relImg (translateTerm t) q)))
        (.existsFst (.and (.pull (.fst A .nat) (.pull (dropTop m k) H))
          (.pull (.prodL (takeTop m k)) (.and (translateTerm t) (.pull (.snd (natVec k) .nat) q))))) :=
      .trans (.andMono (.refl _) (.beckChevalleyExists (takeTop m k) _)) (existsAndR _ _).mp
    let Z := RType.prod A .nat
    let mQ : RMor Z (.prod (natVec m) .nat) := .pair (.comp (dropTop m k) (.fst A .nat)) (.snd A .nat)
    let kWit : RMor Z (.prod A (.prod (natVec m) .nat)) :=
      .pair (.fst A .nat) (.pair (.comp f (.fst A .nat)) (.snd A .nat))
    have hH : MorEq (.comp (.fst (natVec m) .nat) mQ) (.comp (dropTop m k) (.fst A .nat)) := .fstPair _ _
    have hq : MorEq (.comp (.snd (natVec m) .nat) mQ) (.comp (.snd (natVec k) .nat) (.prodL (takeTop m k))) :=
      .trans (.sndPair _ _) (.symm (.sndProdL (takeTop m k)))
    have hZeroQ : MorEq (.comp (zeroDummy (m + 1)) mQ) (.comp (.snd A (.prod (natVec m) .nat)) kWit) :=
      .trans (.pairComp _ _ mQ)
        (.trans (.pairCongr
            (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.symm (.compAssoc _ _ _))))
            (.sndPair _ _))
          (.symm (.sndPair _ _)))
    have hEqF : MorEq (.comp (.prodL f) (.comp (.pair (.fst A (.prod (natVec m) .nat))
        (.comp (.fst (natVec m) .nat) (.snd A (.prod (natVec m) .nat)))) kWit))
        (.pair (.comp f (.fst A .nat)) (.comp f (.fst A .nat))) :=
      .trans (.compCongr (.refl _) (.trans (.pairComp _ _ kWit)
          (.pairCongr (.fstPair _ _) (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.sndPair _ _)) (.fstPair _ _))))))
        (.prodLPair _ _ f)
    have hR : MorEq (.comp (.pair (.fst A (.prod (natVec m) .nat))
        (.comp (.snd (natVec m) .nat) (.snd A (.prod (natVec m) .nat)))) kWit) (.id Z) :=
      .trans (.pairComp _ _ kWit)
        (.trans (.pairCongr (.fstPair _ _) (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.sndPair _ _)) (.sndPair _ _))))
          (.pairEta A .nat))
    let src := RPred.and (.pull (.fst A .nat) (.pull (dropTop m k) H))
      (.pull (.prodL (takeTop m k)) (.and (translateTerm t) (.pull (.snd (natVec k) .nat) q)))
    let dQ : RelProof paTheory src (.pull kWit (.pull (.snd A (.prod (natVec m) .nat)) (translateID1 Q))) :=
      .trans
        (.andIntro
          (.trans (.andElimL _ _) (.trans (.pullCompL _ (dropTop m k) H)
            (.trans (.pullMorEq hH.symm H) (.pullCompR mQ (.fst (natVec m) .nat) H))))
          (.trans (.andElimR _ _) (.trans (.pullMono _ (.andElimR _ _))
            (.trans (.pullCompL _ (.snd (natVec k) .nat) q)
              (.trans (.pullMorEq hq.symm q) (.pullCompR mQ (.snd (natVec m) .nat) q))))))
        (.trans (.pullAndL mQ _ _)
          (.trans (.pullMono mQ (.trans hQ (pullZeroDummyID1 Q).mpr))
            (.trans (.pullCompL mQ (zeroDummy (m + 1)) (translateID1 Q))
              (.trans (.pullMorEq hZeroQ (translateID1 Q))
                (.pullCompR kWit (.snd A (.prod (natVec m) .nat)) (translateID1 Q))))))
    let body := RPred.and (pairRel (.graph f) R) (.pull (.snd A (.prod (natVec m) .nat)) (translateID1 Q))
    let dK : RelProof paTheory src (.pull kWit body) :=
      .trans
        (.andIntro
          (.trans
            (.andIntro
              (.trans (.topIntro _)
                (.trans (eqReflOf (.comp f (.fst A .nat)))
                  (.trans (.pullMorEq hEqF.symm (.eq (natVec m)))
                    (.trans (.pullCompR _ (.prodL f) (.eq (natVec m))) (.pullCompR kWit _ (.graph f))))))
              (.trans (.andElimR _ _)
                (.trans (.pullMono _ (.andElimL _ _))
                  (.trans (translateTermShift m t).mpr
                    (.trans (.pullIdR R) (.trans (.pullMorEq hR.symm R) (.pullCompR kWit _ R)))))))
            (.pullAndL kWit _ _))
          dQ)
        (.pullAndL kWit _ _)
    exact .trans step1
      (.trans
        (.existsIntro
          (.trans dK
            (.trans (.pullMono kWit (.existsUnit body))
              (.trans (.pullCompL kWit (.fst A (.prod (natVec m) .nat)) (.existsFst body))
                (.pullMorEq (.fstPair _ _) (.existsFst body))))))
        eSub.mpr)
  | k, .and φ ψ =>
    .trans
      (.andIntro
        (.trans (.andMono (.refl _) (.pullMono _ (.andElimL _ _))) (instPosAuxOfPos hQ φ))
        (.trans (.andMono (.refl _) (.pullMono _ (.andElimR _ _))) (instPosAuxOfPos hQ ψ)))
      (id1AndEquiv (instPosAux Q φ) (instPosAux Q ψ)).mpr
  | k, .or φ ψ =>
    -- Use classical `or` elimination via `pullOr`: wait — derive `pull m (p ∨ q) ≤ pull m p ∨ pull m q` via `dne`!
    let dOrPull : RelProof paTheory (.pull (takeTop m k) (.or (translatePos0 q φ) (translatePos0 q ψ)))
        (.or (.pull (takeTop m k) (translatePos0 q φ)) (.pull (takeTop m k) (translatePos0 q ψ))) := by
      let p1 := translatePos0 q φ
      let p2 := translatePos0 q ψ
      have hToImp : RelProof paTheory (.or p1 p2) (.impl (.impl p1 (.bot _)) p2) :=
        .orElim (.implIntro (.trans (.andComm p1 _) (.trans (.mp p1 (.bot _)) (.botElim p2))))
          (.implIntro (.andElimL p2 _))
      have hPullImp : RelProof paTheory (.pull (takeTop m k) (.or p1 p2))
          (.impl (.impl (.pull (takeTop m k) p1) (.bot _)) (.pull (takeTop m k) p2)) :=
        .trans (.pullMono (takeTop m k) hToImp)
          (.trans (.pullImplR (takeTop m k) (.impl p1 (.bot _)) p2)
            (.implMono (.trans (.implMono (.refl _) (.botElim _)) (.pullImplL (takeTop m k) p1 (.bot _)))
              (.refl _)))
      let D := RPred.impl (.impl (.pull (takeTop m k) p1) (.bot _)) (.pull (takeTop m k) p2)
      let O := RPred.or (.pull (takeTop m k) p1) (.pull (takeTop m k) p2)
      let dNotP : RelProof paTheory (.and D (.impl O (.bot _))) (.impl (.pull (takeTop m k) p1) (.bot _)) :=
        .implIntro (.trans (.andIntro (.trans (.andElimL _ _) (.andElimR D _))
          (.trans (.andElimR _ _) (.orIntroL _ _))) (.mp O (.bot _)))
      let dP2 : RelProof paTheory (.and D (.impl O (.bot _))) (.pull (takeTop m k) p2) :=
        .trans (.andIntro (.andElimL D _) dNotP) (.mp _ _)
      exact .trans hPullImp
        (.trans (.implIntro (.trans (.andIntro (.andElimR D _) (.trans dP2 (.orIntroR _ _))) (.mp O (.bot _))))
          (.dne O))
    .trans (.andMono (.refl _) dOrPull)
      (.trans
        (.andOrElim
          (.trans (instPosAuxOfPos hQ φ) (.orIntroL _ _))
          (.trans (instPosAuxOfPos hQ ψ) (.orIntroR _ _)))
        (id1OrEquiv (instPosAux Q φ) (instPosAux Q ψ)).mpr)
  | k, .impPA α ψ =>
    .implIntro
      (.trans
        (.andIntro
          (.trans (.andElimL _ _) (.andElimL _ _))
          (.trans
            (.andIntro
              (.trans (.andElimL _ _) (.trans (.andElimR _ _) (.pullImplR (takeTop m k) _ _)))
              (.trans (.andElimR _ _)
                (.trans (by rw [translateID1_paToID1]; exact .refl _) (translateFormShift m α).mp)))
            (.mp _ _)))
        (instPosAuxOfPos hQ ψ))
  | k, .all φ =>
    .forallIntro
      (.trans
        (.andIntro
          (.trans (.pullMono (.fst (natVec (m + k)) .nat) (.andElimL _ _))
            (.pullCompL (.fst (natVec (m + k)) .nat) (dropTop m k) H))
          (.trans (.pullMono (.fst (natVec (m + k)) .nat) (.andElimR _ _))
            (.trans (.pullMono (.fst (natVec (m + k)) .nat) (.beckChevalleyForallR (takeTop m k) _))
              (.trans (.forallCounit (.pull (.prodL (takeTop m k)) (translatePos0 q φ)))
                (.pullMorEq (.refl (takeTop m (k + 1))) _)))))
        (instPosAuxOfPos hQ φ))
  | k, .ex φ =>
    .trans (.andMono (.refl _) (.beckChevalleyExists (takeTop m k) (translatePos0 q φ)))
      (.trans (existsAndR _ _).mp
        (.trans
          (.existsMono
            (.trans
              (.andIntro
                (.trans (.andElimL _ _) (.pullCompL (.fst (natVec (m + k)) .nat) (dropTop m k) H))
                (.trans (.andElimR _ _) (.pullMorEq (.refl (takeTop m (k + 1))) _)))
              (instPosAuxOfPos hQ φ)))
          (id1ExEquiv (n := m + k) (instPosAux (k := k + 1) Q φ)).mpr))

/-- Reverse bridge for `id1Closed`: for `m = 0` and `Q = .lfp Φ (.var 0)`,
`translateID1 (instPos Φ (.lfp Φ (.var 0))) ⊢ pull (snd .nat .nat) (applyPosOp Φ (lfpAtom Φ))`. -/
def instPosAuxClosedLe (Φ : PosForm 1) :
    {k : ℕ} → (φ : PosForm k) →
    RelProof paTheory (translateID1 (instPosAux (m := 0) (.lfp Φ (.var 0)) φ))
      (.pull (takeTop 0 k) (translatePos0 (lfpAtom Φ) φ))
  | k, .pa α =>
    .trans (by dsimp only [instPosAux]; rw [translateID1_paToID1]; exact .refl _)
      (translateFormShift 0 α).mp
  | k, .recVar t => by
    -- `instPosAux (.lfp Φ (.var 0)) (.recVar t) = .lfp Φ (shiftTerm 0 t)`!
    have hEq : substTerm (paramSubst 0 k (shiftTerm 0 t)) (.var 0) = shiftTerm 0 t := rfl
    change RelProof paTheory (relImg (translateTerm (substTerm (paramSubst 0 k (shiftTerm 0 t)) (.var 0))) (lfpAtom Φ))
      (.pull (takeTop 0 k) (relImg (translateTerm t) (lfpAtom Φ)))
    rw [hEq]
    exact .trans (relImgCongr (translateTermShift 0 t) (.refl _)).mp
      (.trans
        (.existsMono (.andMono (.refl _)
          (.trans (.pullMorEq (.symm (.sndProdL (takeTop 0 k))) (lfpAtom Φ))
            (.pullCompR (.prodL (takeTop 0 k)) (.snd (natVec k) .nat) (lfpAtom Φ)))))
        (.trans (.existsMono (.pullAndL (.prodL (takeTop 0 k)) _ _))
          (.beckChevalleyExistsL (takeTop 0 k) _)))
  | k, .and φ ψ =>
    .trans (id1AndEquiv _ _).mp
      (.trans (.andMono (instPosAuxClosedLe Φ φ) (instPosAuxClosedLe Φ ψ))
        (.pullAndL (takeTop 0 k) _ _))
  | k, .or φ ψ =>
    .trans (id1OrEquiv _ _).mp
      (.orElim (.trans (instPosAuxClosedLe Φ φ) (.pullMono _ (.orIntroL _ _)))
        (.trans (instPosAuxClosedLe Φ ψ) (.pullMono _ (.orIntroR _ _))))
  | k, .impPA α ψ =>
    .trans
      (.implMono
        (.trans (translateFormShift 0 α).mpr (by rw [translateID1_paToID1]; exact .refl _))
        (instPosAuxClosedLe Φ ψ))
      (.pullImplL (takeTop 0 k) _ _)
  | k, .all φ =>
    .trans (.forallMono (instPosAuxClosedLe Φ φ))
      (.beckChevalleyForall (takeTop 0 k) (translatePos0 (lfpAtom Φ) φ))
  | k, .ex φ =>
    .trans (id1ExEquiv _).mp
      (.trans (.existsMono (instPosAuxClosedLe Φ φ))
        (.beckChevalleyExistsL (takeTop 0 k) (translatePos0 (lfpAtom Φ) φ)))

/-! ## Part 7: Full syntactic interpretation of $\mathrm{ID}_1$ into `MuProof` (`interpretID1`) -/

def MuProof.refl {A : RType} (p : RPred A) : MuProof p p := .ofRel (.refl p)
def MuProof.mp {A : RType} (p q : RPred A) : MuProof (.and (.impl p q) p) q := .ofRel (.mp p q)
def MuProof.andMono {A : RType} {p₁ p₂ q₁ q₂ : RPred A}
    (d₁ : MuProof p₁ p₂) (d₂ : MuProof q₁ q₂) : MuProof (.and p₁ q₁) (.and p₂ q₂) :=
  .andIntro (.trans (.ofRel (.andElimL p₁ q₁)) d₁) (.trans (.ofRel (.andElimR p₁ q₁)) d₂)

/-- **Main Proof-Theoretic Strength Theorem (`interpretID1`):**
every derivation `d : ID1Deriv φ` in the theory $\mathrm{ID}_1$ of non-iterated
positive inductive definitions (including full PA with arbitrary-parameter induction
over `ID1Form`s and arbitrary-parameter induction for EVERY positive operator `Φ`)
compiles syntactically into `MuProof (.top (natVec n)) (translateID1 φ)`! -/
def interpretID1 : {n : ℕ} → {φ : ID1Form n} → ID1Deriv φ →
    MuProof (.top (natVec n)) (translateID1 φ)
  | _, _, .axK φ ψ =>
    .ofRel (.implIntro (.implIntro (.trans (.andElimL _ (translateID1 ψ)) (.andElimR _ (translateID1 φ)))))
  | _, _, .axS φ ψ χ =>
    let P := translateID1 φ; let Q := translateID1 ψ; let R := translateID1 χ
    let ctx := RPred.and (.and (.and (.top _) (.impl P (.impl Q R))) (.impl P Q)) P
    let hP : RelProof paTheory ctx P := .andElimR _ P
    let hPQ : RelProof paTheory ctx (.impl P Q) := .trans (.andElimL _ P) (.andElimR _ _)
    let hPQR : RelProof paTheory ctx (.impl P (.impl Q R)) :=
      .trans (.andElimL _ P) (.trans (.andElimL _ _) (.andElimR _ _))
    .ofRel (.implIntro (.implIntro (.implIntro
      (.trans (.andIntro (.trans (.andIntro hPQR hP) (.mp P (.impl Q R)))
        (.trans (.andIntro hPQ hP) (.mp P Q))) (.mp Q R)))))
  | _, _, .axDNE φ => .ofRel (.implIntro (.trans (.andElimR _ _) (.dne (translateID1 φ))))
  | _, _, .mp d₁ d₂ => .trans (.andIntro (interpretID1 d₁) (interpretID1 d₂)) (.mp _ _)
  | n, _, .allElim φ t =>
    let P := translateID1 φ; let R := translateTerm t
    .ofRel (.implIntro
      (.trans
        (.trans (.andIntro (.trans (.topIntro _) (translateTermIsFun t).total) (.andElimR _ _))
          (existsAndL R (.forallFst P)).mp)
        (.trans (.existsMono (.andMono (.refl R) (.forallCounit P)))
          (translateID1Subst0 t φ).mpr)))
  | _, _, .allDist φ ψ =>
    let P := translateID1 φ; let Q := translateID1 ψ
    .ofRel (.implIntro (.implIntro (.forallIntro
      (.trans
        (.andIntro
          (.trans (.pullMono _ (.trans (.andElimL _ _) (.andElimR _ _))) (.forallCounit (.impl P Q)))
          (.trans (.pullMono _ (.andElimR _ _)) (.forallCounit P)))
        (.mp P Q)))))
  | n, _, .allWk φ =>
    .ofRel (.implIntro (.forallIntro (.trans (.pullMono (.fst (natVec n) .nat) (.andElimR _ _))
      (translateID1Wk φ).mpr)))
  | _, _, .gen d => .forallIntro (.trans (.ofRel (.topIntro _)) (interpretID1 d))
  | _, _, .eqRefl t => .ofRel (interpretPA (.eqRefl t))
  | n, _, .eqSubst t₁ t₂ φ => by
    let A := natVec n; let R₁ := translateTerm t₁; let R₂ := translateTerm t₂; let P := translateID1 φ
    refine .ofRel (.implIntro (.implIntro ?_))
    let d1 : RelProof paTheory
        (.and (.and (.top A) (translateForm (.eq t₁ t₂))) (translateID1 (substID1Zero t₂ φ)))
        (.and (.existsFst (.and R₁ R₂)) (.existsFst (.and R₂ P))) :=
      .andMono (.trans (.andElimR _ _) (eqFormIffExists t₁ t₂).mp)
        (translateID1Subst0 t₂ φ).mp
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
        (.andMono (.trans (.pullMono _ (.andElimR R₁ R₂)) (.pullMorEq h1 R₂))
          (.trans (.pullMono _ (.andElimL R₂ P)) (.pullMorEq h2 R₂)))
        ((translateTermIsFun t₂).funcAt aY y1 y2)
    let qP : RPred (.prod Y .nat) := .pull (.pair (.comp aY (.fst Y .nat)) (.snd Y .nat)) P
    have hq2 : MorEq (.comp (.pair (.comp aY (.fst Y .nat)) (.snd Y .nat)) (.pair (.id Y) y2)) (.pair aY y2) :=
      .trans (.pairComp _ _ _)
        (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR aY))) (.sndPair _ _))
    have hq1 : MorEq (.comp (.pair (.comp aY (.fst Y .nat)) (.snd Y .nat)) (.pair (.id Y) y1)) (.fst (.prod A .nat) .nat) :=
      .trans (.pairComp _ _ _)
        (.trans (.pairCongr (.trans (.compAssoc _ _ _) (.trans (.compCongr (.refl _) (.fstPair _ _)) (.compIdR aY))) (.sndPair _ _))
          (.trans (.symm (.pairComp _ _ _)) (.trans (.compCongr (.pairEta A .nat) (.refl _)) (.compIdL _))))
    let dP1 : RelProof paTheory
        (.and (.pull (.fst (.prod A .nat) .nat) (.and R₁ R₂)) (.pull (.prodL (.fst A .nat)) (.and R₂ P)))
        (.pull (.fst (.prod A .nat) .nat) (.and R₁ P)) :=
      .trans
        (.andIntro (.trans (.andElimL _ _) (.pullMono _ (.andElimL R₁ R₂)))
          (.trans (.andIntro dEq (.trans (.andElimR _ _) (.trans (.pullMono _ (.andElimR R₂ P))
            (.trans (.pullMorEq (.trans h2 hq2.symm) P) (.pullCompR _ _ P)))))
            (.trans (eqSubstOn y1 y2 qP) (.trans (.pullCompL _ _ P) (.pullMorEq hq1 P)))))
        (.pullAndL (.fst (.prod A .nat) .nat) R₁ P)
    exact .trans d1 (.trans (existsAndL _ _).mp
      (.trans (.existsMono (.trans (.andMono (.refl _) (.beckChevalleyExists (.fst A .nat) _))
        (.trans (existsAndR _ _).mp (.existsIntro dP1)))) (translateID1Subst0 t₁ φ).mpr))
  | _, _, .paSuccNeZero t => .ofRel (interpretPA (.paSuccNeZero t))
  | _, _, .paSuccInj t₁ t₂ => .ofRel (interpretPA (.paSuccInj t₁ t₂))
  | _, _, .paAddZero t => .ofRel (interpretPA (.paAddZero t))
  | _, _, .paAddSucc t₁ t₂ => .ofRel (interpretPA (.paAddSucc t₁ t₂))
  | _, _, .paMulZero t => .ofRel (interpretPA (.paMulZero t))
  | _, _, .paMulSucc t₁ t₂ => .ofRel (interpretPA (.paMulSucc t₁ t₂))
  | n, _, .paInduct φ => by
    let A := natVec n; let P := translateID1 φ
    let H0 := translateID1 (substID1Zero .zero φ)
    let Hs := translateID1 (.all (.impl φ (substID1 (succVar0 n) φ)))
    let H := RPred.and H0 Hs
    let Q : RPred (.prod A .nat) := .impl (.pull (.fst A .nat) H) P
    have hBase : RelProof paTheory (.pull (.snd A .nat) .zero) Q := by
      refine .implIntro ?_
      let h1 : RelProof paTheory (.and (.pull (.snd A .nat) .zero) (.pull (.fst A .nat) H))
          (.and (.pull (.snd A .nat) .zero)
            (.pull (.fst A .nat) (.existsFst (.and (.graph (.constNat A 0)) P)))) :=
        .andMono (.refl _) (.pullMono (.fst A .nat) (.trans (.andElimL H0 Hs) (translateID1Subst0 .zero φ).mp))
      let Y := RType.prod (.prod A .nat) .nat
      let aY : RMor Y A := .comp (.fst A .nat) (.fst (.prod A .nat) .nat)
      let y1 : RMor Y .nat := .comp (.snd A .nat) (.fst (.prod A .nat) .nat)
      let y2 : RMor Y .nat := .snd (.prod A .nat) .nat
      let z0 : RMor Y .nat := .constNat Y 0
      have hG : MorEq (.comp (.prodL (.constNat A 0)) (.prodL (.fst A .nat))) (.pair z0 y2) :=
        .trans (.prodLComp _ _) (.pairCongr (.trans (.compAssoc _ _ _) (.constComp 0 _)) (.refl _))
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
            (.trans (.forallCounit (.impl P (translateID1 (substID1 (succVar0 n) φ))))
              (.implMono (.refl P) (translateID1SuccVar0 φ).mp)))
      exact .trans (.andIntro hImp hP) (.mp P (.pull (.prodR .succ) P))
    have hAll : RelProof paTheory (.top (.prod A .nat)) Q :=
      .natParamSndInduct paAxExh paAxGen hBase hStep
    exact .ofRel (.implIntro (.implIntro (.forallIntro
      (.trans
        (.andIntro (.topIntro _)
          (.pullMono (.fst A .nat)
            (.andIntro (.trans (.andElimL _ _) (.andElimR _ _)) (.andElimR _ _))))
        (.implElim hAll)))))
  | _, _, .id1Closed Φ => by
    -- Goal: `top ≤ ∀ (instPos Φ (lfp Φ (var 0)) → lfp Φ (var 0))` on `natVec 0 = .nat`
    refine .forallIntro (.implIntro ?_)
    -- LHS is `top ∧ translateID1 (instPos Φ (lfp Φ (var 0)))` on `natVec 1 = .nat × .nat`
    -- By `instPosAuxClosedLe Φ Φ`: `≤ pull (takeTop 0 1) (translatePos0 (lfpAtom Φ) Φ)`
    -- Notice `takeTop 0 1 = pair (constNat 0) (snd .nat .nat) = (pair (constNat 0) id) ∘ snd .nat .nat`!
    -- So `≤ pull (snd .nat .nat) (applyPosOp Φ (lfpAtom Φ))` → by `muClosed Φ`: `≤ pull (snd .nat .nat) (lfpAtom Φ)`
    -- `↔ relImg (graph (snd .nat .nat)) (lfpAtom Φ) = translateID1 (lfp Φ (var 0))`!
    have hMor : MorEq (takeTop 0 1) (.comp (.pair (.constNat .nat 0) (.id .nat)) (.snd .nat .nat)) :=
      morEq rfl
    exact .trans (.ofRel (.andElimR _ _))
      (.trans (.ofRel (instPosAuxClosedLe Φ Φ))
        (.trans (.ofRel (.pullMorEq hMor _))
          (.trans (.ofRel (.pullCompR (.snd .nat .nat) (.pair (.constNat .nat 0) (.id .nat)) _))
            (.trans (.pullMono (.snd .nat .nat) (.muClosed Φ))
              (.ofRel (relImgGraph (.snd .nat .nat) (lfpAtom Φ)).mpr)))))
  | n, _, .id1Induct Φ Q => by
    -- Arbitrary-parameter `ID_1` induction derived from UNPARAMETERIZED 1-variable `MuProof.muInduct Φ`!
    -- Context `A = natVec n`. Let `H := ∀ x, instPos Φ Q → Q`.
    -- Define unparameterized `q : RPred .nat := ∀ v : A, H(v) → Q(v, x)`.
    -- Prove `applyPosOp Φ q ≤ q` in `RelProof paTheory` using `instPosAuxOfPos`!
    -- Apply `MuProof.muInduct Φ` to get `lfpAtom Φ ≤ q`, then unfold `∀ v`!
    let A := natVec n
    let H : RPred A := .forallFst (.impl (translateID1 (instPos Φ Q)) (translateID1 Q))
    let q : RPred .nat := .forallFst (.pull (.swap .nat A) (.impl (.pull (.fst A .nat) H) (translateID1 Q)))
    have hQ : RelProof paTheory (.and (.pull (.fst A .nat) H) (.pull (.snd A .nat) q)) (translateID1 Q) := by
      -- Pull `forallCounit` of `q` along `swap A .nat`: `pull snd q ≤ pull swap (pull swap (H → Q)) ↔ H → Q`!
      let sw := RMor.swap A .nat
      let dImp : RelProof paTheory (.pull (.snd A .nat) q)
          (.impl (.pull (.fst A .nat) H) (translateID1 Q)) :=
        .trans (.pullMorEq (.symm (.fstSwap A .nat)) q)
          (.trans (.pullCompR sw (.fst .nat A) q)
            (.trans (.pullMono sw (.forallCounit _))
              (.trans (.pullCompL sw (.swap .nat A) _)
                (.trans (.pullMorEq (.swapSwap A .nat) _) (.pullIdL _)))))
      exact .trans (.andIntro (.trans (.andElimR _ _) dImp) (.andElimL _ _)) (.mp _ _)
    -- Now prove `applyPosOp Φ q ≤ q` inside `RelProof paTheory`!
    have hStep : RelProof paTheory (applyPosOp Φ q) q := by
      refine .forallIntro ?_
      -- Goal on `.nat × A`: `pull (fst .nat A) (applyPosOp Φ q) ≤ pull (swap .nat A) (pull (fst A .nat) H → Q)`
      refine .trans ?_ (.pullImplL (.swap .nat A) (.pull (.fst A .nat) H) (translateID1 Q))
      refine .implIntro ?_
      -- Pull back `instPosAuxOfPos hQ Φ` (which lives on `A × Nat = natVec (n + 1)`) along `swap .nat A`!
      have hInst : RelProof paTheory
          (.and (.pull (.fst A .nat) H) (.pull (takeTop n 1) (translatePos0 q Φ)))
          (translateID1 (instPos Φ Q)) :=
        .trans
          (.andMono (.pullMorEq (.symm (.compIdL (.fst A .nat))) H) (.refl _))
          (instPosAuxOfPos hQ Φ)
      have hOnANat : RelProof paTheory
          (.and (.pull (.fst A .nat) H) (.pull (.snd A .nat) (applyPosOp Φ q)))
          (translateID1 Q) := by
        have hMor : MorEq (.comp (.pair (.constNat .nat 0) (.id .nat)) (.snd A .nat)) (takeTop n 1) :=
          .trans (.pairComp (.constNat .nat 0) (.id .nat) (.snd A .nat))
            (.pairCongr (.trans (.constComp 0 (.snd A .nat)) (.symm (.constComp 0 (.fst A .nat))))
              (.compIdL (.snd A .nat)))
        have hToPos : RelProof paTheory
            (.and (.pull (.fst A .nat) H) (.pull (.snd A .nat) (applyPosOp Φ q)))
            (translateID1 (instPos Φ Q)) :=
          .trans (.andMono (.refl _) (.trans (.pullCompL (.snd A .nat) _ _) (.pullMorEq hMor _))) hInst
        exact .trans
          (.andIntro (.trans (.andElimL _ _) (.forallCounit _)) hToPos)
          (.mp (translateID1 (instPos Φ Q)) (translateID1 Q))
      -- Transport `hOnANat` along `swap .nat A : .nat × A → A × .nat`!
      have hSwapFst : MorEq (.comp (.snd A .nat) (.swap .nat A)) (.fst .nat A) := .sndSwap .nat A
      exact .trans
        (.andIntro
          (.andElimR _ _)
          (.trans (.andElimL _ _) (.trans (.pullMorEq hSwapFst.symm _) (.pullCompR (.swap .nat A) (.snd A .nat) _))))
        (.trans (.pullAndL (.swap .nat A) _ _) (.pullMono (.swap .nat A) hOnANat))
    -- Apply unparameterized `MuProof.muInduct Φ`!
    have hLfp : MuProof (lfpAtom Φ) q := .muInduct Φ (.ofRel hStep)
    -- Conclude `top ≤ H → ∀ x, I_Φ(x) → Q(v, x)`!
    refine .implIntro (.forallIntro (.implIntro ?_))
    -- Context on `A × Nat`: `(pull (fst A .nat) (top ∧ H)) ∧ relImg (graph (snd A .nat)) (lfpAtom Φ)`
    exact .trans
      (.andIntro
        (.trans (.ofRel (.andElimL _ _)) (.ofRel (.pullMono (.fst A .nat) (.andElimR _ _))))
        (.trans (.ofRel (.andElimR _ _))
          (.trans (.ofRel (relImgGraph (.snd A .nat) (lfpAtom Φ)).mp)
            (.pullMono (.snd A .nat) hLfp))))
      (.ofRel hQ)

/-! ## Part 8: Exact semantic faithfulness of $\mathrm{ID}_1$ in `Hstar.Observation.Completion` -/

/-- **Exact semantic faithfulness of the $\mathrm{ID}_1$ translation in `Completion`:**
`(translateID1 φ).prop id1Env v ↔ evalID1 (vecToFin n v) φ` for every `ID1Form n`. -/
theorem translateID1_prop_iff : {n : ℕ} → (φ : ID1Form n) → (v : (natVec n).Carrier) →
    (translateID1 φ).prop id1Env v ↔ evalID1 (vecToFin n v) φ
  | _, .eq t₁ t₂, v => by
    simp only [translateID1, relImg, pairRel, RPred.prop, RMor.fn, evalID1]
    constructor
    · rintro ⟨⟨y₁, y₂⟩, ⟨h1, h2⟩, heq⟩
      rw [(id1Env_paTerm_prop t₁ v y₁).mp h1, (id1Env_paTerm_prop t₂ v y₂).mp h2]; exact heq
    · intro h
      exact ⟨(evalTerm (vecToFin _ v) t₁, evalTerm (vecToFin _ v) t₂),
        ⟨(id1Env_paTerm_prop t₁ v _).mpr rfl, (id1Env_paTerm_prop t₂ v _).mpr rfl⟩, h⟩
  | _, .bot, _ => Iff.rfl
  | _, .impl φ ψ, v => imp_congr (translateID1_prop_iff φ v) (translateID1_prop_iff ψ v)
  | _, .all φ, v => forall_congr' fun k => translateID1_prop_iff φ (v, k)
  | _, .lfp Φ t, v => by
    simp only [translateID1, relImg, RPred.prop, RMor.fn, evalID1]
    constructor
    · rintro ⟨y, hy, hl⟩
      rw [(id1Env_paTerm_prop t v y).mp hy]
      exact (id1Env_lfpAtom_prop Φ y).mp hl
    · intro h
      exact ⟨evalTerm (vecToFin _ v) t, (id1Env_paTerm_prop t v _).mpr rfl,
        (id1Env_lfpAtom_prop Φ _).mpr h⟩

/-- **End-to-end semantic soundness of $\mathrm{ID}_1$ via `MuProof` and `Hstar.Observation.Completion`:**
every $\mathrm{ID}_1$ theorem `d : ID1Deriv φ` holds in the standard least-fixed-point model on `ℕ`,
certified purely through `interpretID1`, `MuProof.sound`, and `translateID1_prop_iff`. -/
theorem id1_sound_in_completion {n : ℕ} {φ : ID1Form n} (d : ID1Deriv φ) (v : Fin n → ℕ) :
    evalID1 v φ := by
  have hsem := (interpretID1 d).sound
  have hprop := (((RPred.top (natVec n)).classifies id1Env).le_iff
    ((translateID1 φ).classifies id1Env)).mpr hsem
  have h := (translateID1_prop_iff φ (finToVec n v)).mp (hprop (finToVec n v) trivial)
  rwa [vecToFin_finToVec] at h

end Hstar.Observation.Completion.PosInd
