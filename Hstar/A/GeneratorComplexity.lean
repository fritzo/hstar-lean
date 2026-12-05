module

public import Hstar.A.Applications
public import Hstar.ConvergenceUndecidable
public import Mathlib.Computability.Reduce
import Hstar.A.Reduction
import Hstar.ConjunctionBounds
import Hstar.ConvergenceRE
import Hstar.Pair.JoinObstruction

/-!
# Closure of A casts has the complexity of totality

Given a partial recursive program, build a behavior whose application to
a stack of bottom values checks that the program halts on the natural
numbers up to the length of the stack. The behavior is TOP exactly when
the program is total. A constant function is a closure precisely when
its value is TOP. This direction uses constant generators. In the
reverse direction, one program tests all numbered observation
obligations with finite convergence bounds on their premises.
-/

@[expose] public noncomputable section

namespace Hstar.PartrecCompiler

open Observation (Behavior)
open Observation.Behavior
open TypeConstruction (IsClosure)
open ClosedLambda (cst lam3 termOf denote_termOf)
open scoped ClosedLambda

local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)
local notation "BOT" => (Bot.bot : Behavior)
local notation "TOP" => (Top.top : Behavior)

/-- The numbered closed generators whose raw casts are closures. -/
def ClosureGeneratorCode (n : ℕ) : Prop :=
  ∃ g : Term, encodeTerm g = n ∧ IsClosure (app aConstructor (Algebra.denote g))

/-- The recursion step with arguments evaluator, recursive call and input.
The evaluator's Scott numeral selects the same continuation at zero and
at every successor. Divergence contributes only the identity alternative. -/
def totalityStep : Behavior :=
  lam3 (let next := .const .k ⋆ (v1 ⋆ (.const .inr ⋆ v0))
    .const .j ⋆ .const .identity ⋆ (v2 ⋆ v0 ⋆ next ⋆ (.const .k ⋆ next)))

theorem totalityStep_apply (eval rec n : Behavior) :
    app (app (app totalityStep eval) rec) n =
      I ⊔ app (app (app eval n) (app K (app rec (inr n)))) (app K (app K (app rec (inr n)))) := by
  unfold totalityStep
  rw [ClosedLambda.lam3_apply]
  change app (app (Algebra.denote .j) I) _ = _
  rw [j_apply]
  rfl

/-- The probe for convergence on the inputs starting at natural number `n`. -/
def totalityProbe (eval : Behavior) (n : ℕ) : Behavior :=
  app (fixed (app totalityStep eval)) (num n)

theorem totalityProbe_unfold (eval : Behavior) (n : ℕ) :
    totalityProbe eval n =
      I ⊔ app (app (app eval (num n)) (app K (totalityProbe eval (n + 1))))
        (app K (app K (totalityProbe eval (n + 1)))) := by
  conv_lhs => rw [totalityProbe, fixed_unfold, totalityStep_apply]
  rfl

section Probe

variable {eval : Behavior} {c : Nat.Partrec.Code}
variable (heval : ∀ n, app eval (num n) = natCode.val (c.eval n))

include heval in
theorem totalityProbe_bot_of_dom (n : ℕ) (h : (c.eval n).Dom) :
    app (totalityProbe eval n) BOT = totalityProbe eval (n + 1) := by
  rw [totalityProbe_unfold, heval, sup_app, Behavior.identity_apply, bot_sup_eq]
  rw [natCode.val_of_mem (Part.get_mem h)]
  change app (app (app (num ((c.eval n).get h)) _) _) BOT = _
  cases (c.eval n).get h with
  | zero => simp only [num, k_apply]
  | succ i => rw [num_succ_apply, k_apply, k_apply]

include heval in
theorem totalityProbe_bot_of_not_dom (n : ℕ) (h : ¬ (c.eval n).Dom) :
    app (totalityProbe eval n) BOT = BOT := by
  rw [totalityProbe_unfold, heval, sup_app, Behavior.identity_apply, bot_sup_eq,
    natCode.val_of_not_dom h, bot_apply, bot_apply, bot_apply]

include heval in
theorem totalityProbe_eq_top_iff : totalityProbe eval 0 = TOP ↔ ∀ n, (c.eval n).Dom := by
  constructor
  · intro ht
    have dom (n : ℕ) (h : totalityProbe eval n = TOP) : (c.eval n).Dom := by
      by_contra hd
      have hb := totalityProbe_bot_of_not_dom heval n hd
      rw [h, top_apply] at hb
      exact _root_.top_ne_bot hb
    intro n
    apply dom
    induction n with
    | zero => exact ht
    | succ n ih =>
      have hb := totalityProbe_bot_of_dom heval n (dom n ih)
      rw [ih, top_apply] at hb
      exact hb.symm
  · intro htotal
    have h (n k : ℕ) :
        applyList (totalityProbe eval n) (List.replicate k BOT) = totalityProbe eval (n + k) := by
      induction k generalizing n with
      | zero => rfl
      | succ k ih =>
        rw [List.replicate_succ, applyList, totalityProbe_bot_of_dom heval n (htotal n), ih]
        rw [Nat.succ_add, Nat.add_succ]
    by_contra hne
    obtain ⟨k, hk⟩ := (ne_top_iff_killed _).mp hne
    rw [h, totalityProbe_unfold] at hk
    exact identity_ne_bot ((le_sup_left.trans_eq hk).antisymm bot_le)

end Probe

/-- A single closed program evaluates any numbered partial recursive
program on any natural-number input when supplied their numeric pair. -/
theorem exists_universal_input : ∃ U : Term, ∀ (c : Nat.Partrec.Code) (n : ℕ),
    app (Algebra.denote U) (num (Nat.pair (Encodable.encode c) n)) = natCode.val (c.eval n) := by
  have hp : Partrec fun p : ℕ => (Denumerable.ofNat Nat.Partrec.Code p.unpair.1).eval p.unpair.2 :=
    Nat.Partrec.Code.eval_part.comp
      ((Computable.ofNat _).comp (Computable.fst.comp Primrec.unpair.to_comp))
      (Computable.snd.comp Primrec.unpair.to_comp)
  obtain ⟨e, he⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hp)
  obtain ⟨U, hU⟩ := exists_program e
  refine ⟨U, fun c n => ?_⟩
  rw [hU, he]
  simp

/-- Only the numeral for the source program varies. All other term
components are fixed closed representatives. -/
def totalityGeneratorTerm (U : Term) (c : Nat.Partrec.Code) : Term :=
  let eval := .app (.app .b U) (.app (termOf pairC) (numTerm (Encodable.encode c)))
  let probe := Term.app (.app .leastFixedPoint (.app (termOf totalityStep) eval)) (numTerm 0)
  .app .k (.app .k (.app .k probe))

theorem computable_totalityGeneratorTerm (U : Term) :
    Computable fun c => encodeTerm (totalityGeneratorTerm U c) := by
  have mk {f g : Nat.Partrec.Code → Term} (hf : Computable fun a => encodeTerm (f a))
      (hg : Computable fun a => encodeTerm (g a)) : Computable fun a => encodeTerm (.app (f a) (g a)) :=
    Computable.succ.comp (Computable.succ.comp (Computable.succ.comp
      ((Primrec₂.natPair.to_comp).comp hf hg)))
  have hnum := (primrec_encodeNum.comp (Primrec.encode (α := Nat.Partrec.Code))).to_comp
  dsimp only [totalityGeneratorTerm]
  repeat first | exact hnum | exact Computable.const _ | apply mk

private theorem constant_function_isClosure_iff (p : Behavior) :
    IsClosure (app K p) ↔ p = TOP := by
  constructor
  · intro h
    have hle := h.extensive TOP
    rw [k_apply] at hle
    exact le_top.antisymm hle
  · rintro rfl
    apply TypeConstruction.isClosure_of_extensive_idempotent
    · intro x
      rw [k_apply]
      exact le_top
    · intro x
      rw [k_apply, k_apply]

theorem totalityGeneratorTerm_spec (U : Term)
    (hU : ∀ (c : Nat.Partrec.Code) (n : ℕ),
      app (Algebra.denote U) (num (Nat.pair (Encodable.encode c) n)) = natCode.val (c.eval n))
    (c : Nat.Partrec.Code) :
    IsClosure (app aConstructor (Algebra.denote (totalityGeneratorTerm U c))) ↔
      ∀ n, (c.eval n).Dom := by
  let eval := Algebra.comp (Algebra.denote U) (app pairC (num (Encodable.encode c)))
  have heval (n : ℕ) : app eval (num n) = natCode.val (c.eval n) := by
    change app (Algebra.comp (Algebra.denote U) (app pairC (num (Encodable.encode c)))) (num n) = _
    rw [Behavior.comp_apply, pair_num, hU]
  let program : Term := .app (.app .b U) (.app (termOf pairC) (numTerm (Encodable.encode c)))
  have hprogram : (Algebra.denote program : Behavior) = eval := by
    change Algebra.comp (Algebra.denote U)
      (app (Algebra.denote (termOf pairC)) (Algebra.denote (numTerm _))) = eval
    rw [denote_termOf, denote_numTerm]
  let probe := app (app (Algebra.denote Term.leastFixedPoint)
    (app (Algebra.denote (termOf totalityStep)) (Algebra.denote program)))
    (Algebra.denote (numTerm 0))
  have hp : probe = totalityProbe eval 0 := by
    dsimp only [probe]
    rw [leastFixedPoint_apply, denote_termOf, hprogram, denote_numTerm, totalityProbe]
  change IsClosure (app aConstructor (app K (app K (app K probe)))) ↔ _
  rw [aBind_constant _ (app K probe) (fun r s => by rw [k_apply, k_apply]),
    constant_function_isClosure_iff, hp, totalityProbe_eq_top_iff heval]

/-- A computable translation from program totality to generator closure. -/
theorem totality_manyOne_generatorClosure :
    (fun c : Nat.Partrec.Code => ∀ n, (c.eval n).Dom) ≤₀ ClosureGeneratorCode := by
  obtain ⟨U, hU⟩ := exists_universal_input
  refine ⟨_, computable_totalityGeneratorTerm U, fun c => ?_⟩
  constructor
  · intro hc
    exact ⟨_, rfl, (totalityGeneratorTerm_spec U hU c).mpr hc⟩
  · rintro ⟨g, hg, hc⟩
    rw [encodeTerm_injective hg] at hc
    exact (totalityGeneratorTerm_spec U hU c).mp hc

/-! ## The reduction to totality -/

private def applyCode (f x : ℕ) : ℕ := Nat.pair f x + 3

private theorem primrec_applyCode : Primrec₂ applyCode :=
  Primrec.nat_add.comp Primrec₂.natPair (Primrec.const 3)

private theorem convergesCode_of_encoded (t : Term) :
    ConvergesCode (encodeTerm t) ↔ (Algebra.denote t : Behavior) ≠ BOT := by
  rw [denote_eq, ← converges_iff_ne_bot]
  constructor
  · rintro ⟨u, hu, hc⟩
    rwa [encodeTerm_injective hu] at hc
  · exact fun hc => ⟨t, rfl, hc⟩

private theorem applyCode_stack (t : Term) (xs : List Term) :
    ConvergesCode ((xs.map encodeTerm).foldl applyCode (encodeTerm t)) ↔
      applyList (Algebra.denote t) (xs.map Algebra.denote) ≠ BOT := by
  induction xs generalizing t with
  | nil => exact convergesCode_of_encoded t
  | cons x xs ih => exact ih (.app t x)

private theorem represents_stack (xs : List ℕ) :
    ∃ ts : List Term, ts.map encodeTerm = xs := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨t, ht⟩ := encodeTerm_surjective x
    obtain ⟨ts, hts⟩ := ih
    exact ⟨t :: ts, by rw [List.map_cons, ht, hts]⟩

private theorem represents_behavior_stack (xs : List Observation.Code) :
    ∃ ts : List Term, ts.map Algebra.denote = xs.map ofCode := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨t, ht⟩ := exists_term (ofCode x)
    obtain ⟨ts, hts⟩ := ih
    exact ⟨t :: ts, by rw [List.map_cons, List.map_cons, ht, hts]⟩

private theorem term_le_iff_code_stacks (t u : Term) :
    (Algebra.denote t : Behavior) ≤ Algebra.denote u ↔
      ∀ xs : List ℕ, ConvergesCode (xs.foldl applyCode (encodeTerm t)) →
        ConvergesCode (xs.foldl applyCode (encodeTerm u)) := by
  constructor
  · intro h xs
    obtain ⟨ts, rfl⟩ := represents_stack xs
    rw [applyCode_stack, applyCode_stack]
    intro ht hu
    exact ht (((applyList_mono h _).trans_eq hu).antisymm bot_le)
  · intro h
    apply (traces_le_iff _ _).mp
    intro xs hx
    obtain ⟨ts, hts⟩ := represents_behavior_stack xs
    specialize h (ts.map encodeTerm)
    rw [applyCode_stack, applyCode_stack, hts] at h
    rw [trace_iff_applyList_ne_bot] at hx ⊢
    exact h hx

private def codeCast (g : ℕ) : ℕ := applyCode (encodeTerm Term.aConstructor) g

private def codeSquare (c : ℕ) : ℕ := applyCode (applyCode (encodeTerm Term.b) c) c

private def decodedStack (n : ℕ) : List ℕ := (Encodable.decode n).getD []

private def leftObservation (g q : ℕ) : ℕ :=
  let term := if q.unpair.1 = 0 then encodeTerm Term.identity else codeSquare (codeCast g)
  (decodedStack q.unpair.2).foldl applyCode term

private def rightObservation (g q : ℕ) : ℕ :=
  (decodedStack q.unpair.2).foldl applyCode (codeCast g)

private theorem primrec_decodedStack : Primrec decodedStack :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const [])

private theorem primrec_foldApply : Primrec₂ (fun (_ : ℕ × ℕ) (p : ℕ × ℕ) => applyCode p.1 p.2) :=
  (primrec_applyCode.comp Primrec.fst Primrec.snd).comp Primrec.snd

private theorem primrec₂_leftObservation : Primrec₂ leftObservation := by
  have hcast := primrec_applyCode.comp (Primrec.const (encodeTerm Term.aConstructor))
    (Primrec.fst : Primrec (Prod.fst : ℕ × ℕ → ℕ))
  have hsq := primrec_applyCode.comp
    (primrec_applyCode.comp (Primrec.const (encodeTerm Term.b)) hcast) hcast
  exact Primrec.list_foldl (primrec_decodedStack.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)) (Primrec.const 0))
      (Primrec.const (encodeTerm Term.identity)) hsq)
    primrec_foldApply

private theorem primrec₂_rightObservation : Primrec₂ rightObservation :=
  Primrec.list_foldl (primrec_decodedStack.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
    (primrec_applyCode.comp (Primrec.const (encodeTerm Term.aConstructor)) Primrec.fst)
    primrec_foldApply

private theorem generatorClosure_iff_observations (g : ℕ) :
    ClosureGeneratorCode g ↔
      ∀ q, ConvergesCode (leftObservation g q) → ConvergesCode (rightObservation g q) := by
  obtain ⟨t, rfl⟩ := encodeTerm_surjective g
  let c := Term.app .aConstructor t
  let sq := Term.app (.app .b c) c
  have hc : encodeTerm c = codeCast (encodeTerm t) := rfl
  have hs : encodeTerm sq = codeSquare (codeCast (encodeTerm t)) := rfl
  have hclosure : ClosureGeneratorCode (encodeTerm t) ↔
      I ≤ (Algebra.denote c : Behavior) ∧ (Algebra.denote sq : Behavior) ≤ Algebra.denote c := by
    constructor
    · rintro ⟨u, hu, h⟩
      rw [encodeTerm_injective hu] at h
      refine ⟨h.identity_le, Algebra.le_of_app_le fun x => ?_⟩
      change app (Algebra.comp (Algebra.denote c) (Algebra.denote c)) x ≤ app (Algebra.denote c) x
      rw [Behavior.comp_apply]
      exact (h.idempotent x).le
    · rintro ⟨he, hi⟩
      refine ⟨t, rfl, TypeConstruction.isClosure_of_extensive_idempotent
        (fun x => (Algebra.identity_apply x).ge.trans (app_mono he le_rfl)) ?_⟩
      intro x
      change app (Algebra.denote c) (app (Algebra.denote c) x) = app (Algebra.denote c) x
      exact ((Behavior.comp_apply _ _ _).ge.trans (app_mono hi le_rfl)).antisymm
        ((Algebra.identity_apply _).ge.trans (app_mono he le_rfl))
  rw [hclosure, term_le_iff_code_stacks, term_le_iff_code_stacks, hc, hs]
  constructor
  · rintro ⟨hI, hh⟩ q
    unfold leftObservation rightObservation
    split
    · exact hI _
    · exact hh _
  · intro h
    constructor
    · intro xs
      simpa only [leftObservation, rightObservation, Nat.unpair_pair, decodedStack, Encodable.encodek,
        Option.getD_some, ite_true] using h (Nat.pair 0 (Encodable.encode xs))
    · intro xs
      simpa only [leftObservation, rightObservation, Nat.unpair_pair, decodedStack, Encodable.encodek,
        Option.getD_some, Nat.one_ne_zero, ite_false] using h (Nat.pair 1 (Encodable.encode xs))

private theorem exists_code_with_domain {p : ℕ → Prop} (hp : REPred p) :
    ∃ c : Nat.Partrec.Code, ∀ n, (c.eval n).Dom ↔ p n := by
  change Partrec (fun n => Part.assert (p n) fun _ => Part.some ()) at hp
  have hm := hp.map ((Computable.const (0 : ℕ)).to₂ : Computable₂ fun (_ : ℕ) (_ : Unit) => 0)
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hm)
  exact ⟨c, fun n => by rw [hc]; exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, trivial⟩⟩⟩

private theorem eval_domain_iff_fuel (c : Nat.Partrec.Code) (n : ℕ) :
    (c.eval n).Dom ↔ ∃ k, (Nat.Partrec.Code.evaln k c n).isSome = true := by
  rw [Part.dom_iff_mem]
  simp only [Nat.Partrec.Code.evaln_complete, Option.isSome_iff_exists, Option.mem_def]
  exact exists_comm

/-- The closure question reduces to totality. On input consisting of an
observation and a fuel bound, the program returns immediately when the
source observation has no witness within that bound. Otherwise it waits
for the corresponding target observation to succeed. -/
theorem generatorClosure_manyOne_totality :
    ClosureGeneratorCode ≤₀ (fun c : Nat.Partrec.Code => ∀ n, (c.eval n).Dom) := by
  have hleftRE : REPred (fun n : ℕ => ConvergesCode (leftObservation n.unpair.1 n.unpair.2)) :=
    Partrec.comp convergence_re ((show Primrec _ from primrec₂_leftObservation).comp
      Primrec.unpair).to_comp
  have hrightRE : REPred (fun n : ℕ => ConvergesCode (rightObservation n.unpair.1 n.unpair.2)) :=
    Partrec.comp convergence_re ((show Primrec _ from primrec₂_rightObservation).comp
      Primrec.unpair).to_comp
  obtain ⟨leftCode, hleft⟩ := exists_code_with_domain hleftRE
  obtain ⟨rightCode, hright⟩ := exists_code_with_domain hrightRE
  let input := fun n : ℕ => Nat.pair n.unpair.1 n.unpair.2.unpair.1
  let fuel := fun n : ℕ => n.unpair.2.unpair.2
  have hinput : Primrec input := Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
  have hfuel : Primrec fuel :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have hevaln : Computable fun n => (Nat.Partrec.Code.evaln (fuel n) leftCode (input n)).isSome :=
    (Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
      (Primrec.pair (Primrec.pair hfuel (Primrec.const leftCode)) hinput))).to_comp
  have hp : Partrec fun n =>
      bif (Nat.Partrec.Code.evaln (fuel n) leftCode (input n)).isSome then rightCode.eval (input n)
        else Part.some 0 :=
    Partrec.cond hevaln
      (Nat.Partrec.Code.eval_part.comp (Computable.const rightCode) hinput.to_comp)
      (Computable.const (0 : ℕ)).partrec
  obtain ⟨program, hprogram⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hp)
  have hrun (g q k : ℕ) :
      (program.curry g).eval (Nat.pair q k) =
        (bif (Nat.Partrec.Code.evaln k leftCode (Nat.pair g q)).isSome then rightCode.eval (Nat.pair g q)
          else Part.some 0) := by
    rw [Nat.Partrec.Code.eval_curry, hprogram]
    simp only [input, fuel, Nat.unpair_pair]
  refine ⟨program.curry, Nat.Partrec.Code.primrec₂_curry.to_comp.comp (Computable.const program)
    Computable.id, fun g => ?_⟩
  rw [generatorClosure_iff_observations]
  constructor
  · intro h n
    rw [← Nat.pair_unpair n, hrun]
    cases hsuccess : (Nat.Partrec.Code.evaln n.unpair.2 leftCode
        (Nat.pair g n.unpair.1)).isSome with
    | false => trivial
    | true =>
      apply (hright _).mpr
      simp only [Nat.unpair_pair]
      apply h
      have hdom := (eval_domain_iff_fuel leftCode (Nat.pair g n.unpair.1)).mpr ⟨_, hsuccess⟩
      simpa only [Nat.unpair_pair] using (hleft _).mp hdom
  · intro h q hq
    have hl := (hleft (Nat.pair g q)).mpr (by simpa only [Nat.unpair_pair] using hq)
    obtain ⟨k, hk⟩ := (eval_domain_iff_fuel _ _).mp hl
    have hr := h (Nat.pair q k)
    rw [hrun, hk] at hr
    simpa only [Nat.unpair_pair] using (hright _).mp hr

end Hstar.PartrecCompiler
