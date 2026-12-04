module

public import Hstar.Hereditary.CodeGenerators

/-!
# Code combinators

A one-variable code can be written with three constants, so that a simple
grammar over them produces only codes. A code term maps the pair
`<r, s>` of the bound atom to the pair `<tau+, tau->` of retract and
section actions:

* `VAR = I`, the bound atom,
* `ANY = K <I, I>`, the payload type,
* `ARR a b = fun p => <snd (a p) -> fst (b p), fst (a p) -> snd (b p)>`,
  where `x -> y` is `TypeConstruction.arrow x y = fun f => y o f o x`.

`codeGen c = fun r s => fst (c <r, s>)` is the A generator of a code
term. Every term built from `VAR`, `ANY` and `ARR` is the code term of a
code (`codeTerm`), its generator satisfies `IsCodeGen`
(`codeTerm_isCodeGen`), and A at its generator is the code cast
(`aConstructor_codeGen`). So A at the generator of every such term is a
closure that preserves finite joins (`codeTerm_isClosure`,
`codeTerm_preservesJoin`, `codeTerm_bot`), with no polarity condition.
The grammar `c ::= VAR | ANY | ARR c c` is `IsCodeTerm`, and every term it
generates gives a closure (`IsCodeTerm.isClosure`). So a context-free
grammar over three constants samples exactly the one-variable codes.
-/

@[expose] public section

namespace Hstar.Hereditary

open Observation (Behavior)
open Observation.Behavior

namespace CodeCombinator

/-- The first projection selector `K`. -/
abbrev fstSel : Behavior := Algebra.denote .k

/-- The second projection selector `K I`. -/
abbrev sndSel : Behavior := app (Algebra.denote .k) (Algebra.denote .identity)

theorem pair_fst (x y : Behavior) : app (Algebra.pair x y) fstSel = x := by
  change Algebra.app (Algebra.app (Algebra.app (Algebra.denote .pair) x) y) (Algebra.denote .k) = x
  rw [Algebra.pair_apply, Algebra.k_apply]

theorem pair_snd (x y : Behavior) : app (Algebra.pair x y) sndSel = y := by
  change Algebra.app (Algebra.app (Algebra.app (Algebra.denote .pair) x) y)
    (Algebra.app (Algebra.denote .k) (Algebra.denote .identity)) = y
  rw [Algebra.pair_apply, Algebra.k_apply]
  exact Behavior.identity_apply y

/-- Constants available to the code combinators: pairing, the arrow
action, and the two selectors. -/
def env : Fin 4 → Behavior :=
  Fin.cases (Algebra.denote .pair)
    (Fin.cases (Algebra.denote .typeArrow) (Fin.cases fstSel (Fin.cases sndSel Fin.elim0)))

/-- `VAR = I`. -/
def var : Behavior := Algebra.denote .identity

/-- `ANY = K <I, I>`. -/
def any : Behavior :=
  app (Algebra.denote .k) (Algebra.pair (Algebra.denote .identity) (Algebra.denote .identity))

/-- `fun a b p => <snd (a p) -> fst (b p), fst (a p) -> snd (b p)>`. -/
def arrTerm : LambdaKappa 4 :=
  .lam (.lam (.lam
    (.app (.app (.var 3)
      (.app (.app (.var 4) (.app (.app (.var 2) (.var 0)) (.var 6)))
        (.app (.app (.var 1) (.var 0)) (.var 5))))
      (.app (.app (.var 4) (.app (.app (.var 2) (.var 0)) (.var 5)))
        (.app (.app (.var 1) (.var 0)) (.var 6))))))

/-- `ARR`. -/
def arr : Behavior := arrTerm.denote env

theorem arr_apply (a b p : Behavior) :
    app (app (app arr a) b) p =
      Algebra.pair
        (TypeConstruction.arrow (app (app a p) sndSel) (app (app b p) fstSel))
        (TypeConstruction.arrow (app (app a p) fstSel) (app (app b p) sndSel)) := by
  rw [arr, arrTerm, LambdaKappa.denote_lam_apply, LambdaKappa.denote_lam_apply,
    LambdaKappa.denote_lam_apply]
  rfl

/-- `fun c r s => fst (c <r, s>)` and `fun c r s => snd (c <r, s>)`,
before abstracting `c`. -/
def genTerm (sel : Fin 4) : LambdaKappa 4 :=
  .lam (.lam (.lam
    (.app (.app (.var 2) (.app (.app (.var 3) (.var 1)) (.var 0))) (.var (sel.addNat 3)))))

/-- The A generator of a code term. -/
def codeGen : Behavior := (genTerm 2).denote env

/-- The section generator of a code term. -/
def codeSec : Behavior := (genTerm 3).denote env

theorem codeGen_apply (c r s : Behavior) :
    app (app (app codeGen c) r) s = app (app c (Algebra.pair r s)) fstSel := by
  rw [codeGen, genTerm, LambdaKappa.denote_lam_apply, LambdaKappa.denote_lam_apply,
    LambdaKappa.denote_lam_apply]
  rfl

theorem codeSec_apply (c r s : Behavior) :
    app (app (app codeSec c) r) s = app (app c (Algebra.pair r s)) sndSel := by
  rw [codeSec, genTerm, LambdaKappa.denote_lam_apply, LambdaKappa.denote_lam_apply,
    LambdaKappa.denote_lam_apply]
  rfl

end CodeCombinator

open CodeCombinator

/-- The code term of a one-variable code, built from `VAR`, `ANY` and `ARR`. -/
def codeTerm : Code 1 → Behavior
  | .atom none => CodeCombinator.any
  | .atom (some _) => CodeCombinator.var
  | .arrow a b => app (app arr (codeTerm a)) (codeTerm b)

private theorem codePairAt_arrow' (a b : Code 1) (r s : Behavior) :
    codePairAt (.arrow a b) r s =
      (TypeConstruction.arrow (codePairAt a r s).2 (codePairAt b r s).1,
        TypeConstruction.arrow (codePairAt a r s).1 (codePairAt b r s).2) := by
  refine Prod.ext ?_ ?_ <;> apply ext <;> intro f <;> apply ext <;> intro x
  · rw [TypeConstruction.arrow_apply, probe_retract_at]
  · rw [TypeConstruction.arrow_apply, probe_section_at]

/-- A code term sends the pair of the bound atom to the pair of the code. -/
theorem codeTerm_apply (t : Code 1) (r s : Behavior) :
    app (codeTerm t) (Algebra.pair r s) =
      Algebra.pair (codePairAt t r s).1 (codePairAt t r s).2 := by
  induction t with
  | atom o =>
    cases o with
    | none =>
      rw [codeTerm, CodeCombinator.any, k_apply]
      rfl
    | some i =>
      rw [codeTerm, CodeCombinator.var, Behavior.identity_apply]
      rfl
  | arrow a b ha hb =>
    rw [codeTerm, arr_apply, ha, hb, pair_fst, pair_fst, pair_snd, pair_snd, codePairAt_arrow']

theorem codeGen_codeTerm (t : Code 1) (r s : Behavior) :
    app (app (app codeGen (codeTerm t)) r) s = (codePairAt t r s).1 := by
  rw [codeGen_apply, codeTerm_apply, pair_fst]

theorem codeSec_codeTerm (t : Code 1) (r s : Behavior) :
    app (app (app codeSec (codeTerm t)) r) s = (codePairAt t r s).2 := by
  rw [codeSec_apply, codeTerm_apply, pair_snd]

/-- The generators of every code term are related by `IsCodeGen`. -/
theorem codeTerm_isCodeGen (t : Code 1) :
    IsCodeGen (app codeGen (codeTerm t)) (app codeSec (codeTerm t)) := by
  induction t with
  | atom o =>
    cases o with
    | none =>
      exact .any (fun r s => codeGen_codeTerm (.atom none) r s)
        (fun r s => codeSec_codeTerm (.atom none) r s)
    | some i =>
      exact .var (fun r s => codeGen_codeTerm (.atom (some i)) r s)
        (fun r s => codeSec_codeTerm (.atom (some i)) r s)
  | arrow a b ha hb =>
    refine .arrow ha hb (fun r s => ?_) (fun r s => ?_)
    · rw [codeGen_codeTerm, codeSec_codeTerm, codeGen_codeTerm, codePairAt_arrow']
    · rw [codeSec_codeTerm, codeGen_codeTerm, codeSec_codeTerm, codePairAt_arrow']

/-- A at the generator of a code term is the code cast. -/
theorem aConstructor_codeGen (t : Code 1) :
    app aConstructor (app codeGen (codeTerm t)) = codeRaw t :=
  aConstructor_eq_codeRaw (codeGen_codeTerm t)

/-- A at the generator of every code term is a closure. -/
theorem codeTerm_isClosure (t : Code 1) :
    TypeConstruction.IsClosure (app aConstructor (app codeGen (codeTerm t))) :=
  (codeTerm_isCodeGen t).isClosure

/-- A at the generator of every code term preserves binary joins. -/
theorem codeTerm_preservesJoin (t : Code 1) :
    PreservesJoin (app aConstructor (app codeGen (codeTerm t))) :=
  (codeTerm_isCodeGen t).preservesJoin

/-- A at the generator of every code term is strict. -/
theorem codeTerm_bot (t : Code 1) :
    app (app aConstructor (app codeGen (codeTerm t))) ⊥ = ⊥ :=
  (codeTerm_isCodeGen t).bot

/-! ## The grammar of code terms -/

/-- Terms generated by the grammar `c ::= VAR | ANY | ARR c c`. -/
inductive IsCodeTerm : Behavior → Prop
  | var : IsCodeTerm CodeCombinator.var
  | any : IsCodeTerm CodeCombinator.any
  | arr {a b : Behavior} : IsCodeTerm a → IsCodeTerm b → IsCodeTerm (app (app arr a) b)

theorem IsCodeTerm.exists_code {c : Behavior} (hc : IsCodeTerm c) :
    ∃ t : Code 1, codeTerm t = c := by
  induction hc with
  | var => exact ⟨.atom (some 0), rfl⟩
  | any => exact ⟨.atom none, rfl⟩
  | arr _ _ ha hb =>
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨.arrow a b, rfl⟩

/-- Every term of the grammar gives, through A, a closure. -/
theorem IsCodeTerm.isClosure {c : Behavior} (hc : IsCodeTerm c) :
    TypeConstruction.IsClosure (app aConstructor (app codeGen c)) := by
  obtain ⟨t, rfl⟩ := hc.exists_code
  exact codeTerm_isClosure t

/-- Every term of the grammar gives, through A, a cast preserving binary joins. -/
theorem IsCodeTerm.preservesJoin {c : Behavior} (hc : IsCodeTerm c) :
    PreservesJoin (app aConstructor (app codeGen c)) := by
  obtain ⟨t, rfl⟩ := hc.exists_code
  exact codeTerm_preservesJoin t

/-- Every term of the grammar gives, through A, a strict cast. -/
theorem IsCodeTerm.bot {c : Behavior} (hc : IsCodeTerm c) :
    app (app aConstructor (app codeGen c)) ⊥ = ⊥ := by
  obtain ⟨t, rfl⟩ := hc.exists_code
  exact codeTerm_bot t

end Hstar.Hereditary
