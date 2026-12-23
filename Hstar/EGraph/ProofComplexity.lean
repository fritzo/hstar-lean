module

public import Hstar.Diffusion.QuotientZeta
public import Hstar.EGraph.Atlas
public import Hstar.EGraph.BottomUp
import Hstar.ConvergenceRE
import Mathlib.Computability.Halting
public import Hstar.ConvergenceUndecidable
import Hstar.EGraph.DivObstruction

/-!
# Certificate length and shared extensional equations

One closed divergence test controls a family of distinct raw equations. A
computable checker can miss an entire divergent family. On convergent
families, no computable length bound covers every size, even for the shared
core equation. The corresponding facts can be imported once and reused
through application congruence.
-/

@[expose] public section

namespace Hstar.EGraph.ProofComplexity

open Hstar.Observation (Behavior)
open Hstar.PartrecCompiler
open Hstar.Diffusion
open scoped Hstar.Algebra

/-- A pair whose first field is the constant-function combinator. -/
def guard (y : Term) : Term := .app (.app .pair .k) y

/-- The same divergence test in every context of a query family. -/
def query (u y : Term) : Term := .join (.app .div u) (guard y)

theorem guard_ne_top (y : Term) : denoteTerm (guard y) ≠ denoteTerm .top := by
  intro heq
  have h := congrArg (fun f : Behavior =>
    Behavior.app (Behavior.app (Behavior.app f (denoteTerm .k)) Bot.bot) Bot.bot) heq
  change (((((Algebra.denote Term.pair ⬝ Algebra.denote Term.k) ⬝
    Algebra.denote y) ⬝ Algebra.denote Term.k) ⬝ (Bot.bot : Behavior)) ⬝ Bot.bot) =
    (((Algebra.denote Term.top ⬝ Algebra.denote Term.k) ⬝ Bot.bot) ⬝ Bot.bot) at h
  rw [Algebra.pair_apply] at h
  change ((CombinatoryAlgebra.k : Behavior) ⬝ Algebra.denote Term.k ⬝
    Algebra.denote y ⬝ Bot.bot ⬝ Bot.bot) = _ at h
  simp only [Algebra.app, CombinatoryAlgebra.app_k] at h
  change ((CombinatoryAlgebra.k : Behavior) ⬝ Bot.bot ⬝ Bot.bot) =
    Algebra.denote Term.top ⬝ Algebra.denote Term.k ⬝ Bot.bot ⬝ Bot.bot at h
  simp only [Algebra.app, CombinatoryAlgebra.app_k, Behavior.denote_top] at h
  change (Bot.bot : Behavior) =
    Behavior.app (Behavior.app (Behavior.app Top.top (denoteTerm .k)) Bot.bot) Bot.bot at h
  rw [Behavior.top_apply, Behavior.top_apply, Behavior.top_apply] at h
  exact Behavior.bot_ne_top h

theorem denote_query (u y : Term) :
    denoteTerm (query u y) = denoteTerm (.app .div u) ⊔ denoteTerm (guard y) :=
  Behavior.j_apply _ _

theorem query_eq_guard_iff (u y : Term) :
    denoteTerm (query u y) = denoteTerm (guard y) ↔
      denoteTerm (.app .div u) = Bot.bot := by
  rw [denote_query]
  rcases Behavior.div_range (denoteTerm u) with h | h
  · change denoteTerm (.app .div u) = Bot.bot at h
    simp only [h, bot_sup_eq]
  · change denoteTerm (.app .div u) = Top.top at h
    rw [h, top_sup_eq]
    exact iff_of_false (fun he => guard_ne_top y (he.symm.trans Behavior.denote_top.symm))
      (Ne.symm Behavior.bot_ne_top)

theorem query_eq_top_iff (u y : Term) :
    denoteTerm (query u y) = denoteTerm .top ↔
      denoteTerm (.app .div u) = Top.top := by
  rw [denote_query]
  rcases Behavior.div_range (denoteTerm u) with h | h
  · change denoteTerm (.app .div u) = Bot.bot at h
    rw [h, bot_sup_eq]
    exact iff_of_false (guard_ne_top y) Behavior.bot_ne_top
  · change denoteTerm (.app .div u) = Top.top at h
    change (_ = (Algebra.denote .top : Behavior)) ↔ _
    simp only [h, top_sup_eq, Behavior.denote_top]

/-- Fixed coefficient in the leaf count of a query. -/
def overhead : ℕ := Term.j.leafCount + Term.div.leafCount + Term.pair.leafCount + Term.k.leafCount

theorem query_leafCount (u y : Term) :
    (query u y).leafCount = u.leafCount + y.leafCount + overhead := by
  simp only [query, guard, overhead, Term.join, Term.leafCount_app]
  ac_rfl

theorem query_injective (u : Term) : Function.Injective (query u) := by
  intro a b h
  simpa [query, Term.join, guard] using h

/-- A total computable checker on encoded left and right terms and a binary
certificate. A certificate numbered `p` is the binary expansion of `p + 1`
with its leading one removed. Acceptance implies contextual equality. -/
structure Checker where
  accept : ℕ × ℕ × ℕ → Bool
  computable : Computable accept
  sound : ∀ {u v : Term} {certificate : ℕ},
    accept (encodeTerm u, encodeTerm v, certificate) = true → denoteTerm u = denoteTerm v

/-- A checker accepts this certificate for the written equation. -/
def Checker.Accepts (V : Checker) (u v : Term) (certificate : ℕ) : Prop :=
  V.accept (encodeTerm u, encodeTerm v, certificate) = true

/-- Binary length after removing the leading marker. -/
def certificateLength (p : ℕ) : ℕ := (p + 1).log2

private theorem certificateLength_le (p length : ℕ) :
    certificateLength p ≤ length ↔ p < 2 ^ (length + 1) - 1 := by
  have hp := Nat.log2_lt (n := p + 1) (k := length + 1) (by omega)
  unfold certificateLength
  omega

private def appCode (f x : ℕ) : ℕ := Nat.pair f x + 3

private theorem primrec_appCode : Primrec₂ appCode :=
  (Primrec.nat_add.comp Primrec₂.natPair (Primrec.const 3)).to₂

private def guardCode (y : ℕ) : ℕ := appCode (appCode (encodeTerm .pair) (encodeTerm .k)) y

private def queryCode (u y : ℕ) : ℕ :=
  appCode (appCode (encodeTerm .j) (appCode (encodeTerm .div) u)) (guardCode y)

private theorem primrec_guardCode : Primrec guardCode :=
  primrec_appCode.comp (Primrec.const _) Primrec.id

private theorem primrec_queryCode : Primrec₂ queryCode :=
  (primrec_appCode.comp (primrec_appCode.comp (Primrec.const _)
    (primrec_appCode.comp (Primrec.const _) Primrec.fst))
    (primrec_guardCode.comp Primrec.snd)).to₂

private theorem guardCode_encode (y : Term) : guardCode (encodeTerm y) = encodeTerm (guard y) := rfl

private theorem queryCode_encode (u y : Term) :
    queryCode (encodeTerm u) (encodeTerm y) = encodeTerm (query u y) := rfl

private theorem re_exists_nat {α : Type*} [Primcodable α] {test : α → ℕ → Bool}
    (htest : Computable₂ test) : REPred fun a => ∃ n, test a n = true := by
  refine (Partrec.rfind (p := fun a n => Part.some (test a n)) htest.partrec).dom_re.of_eq fun a => ?_
  refine Nat.rfind_dom.trans ⟨?_, ?_⟩
  · rintro ⟨n, hn, _⟩
    exact ⟨n, (Part.mem_some_iff.mp hn).symm⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, Part.mem_some_iff.mpr hn.symm, fun _ => trivial⟩

/-- Some divergent core and its entire guarded family evade the checker. -/
theorem exists_uncertified_family (V : Checker) :
    ∃ u : Term, denoteTerm (.app .div u) = Bot.bot ∧
      (∀ p, ¬ V.Accepts (.app .div u) .bottom p) ∧
      ∀ y p, ¬ V.Accepts (query u y) (guard y) p := by
  obtain ⟨U, hU⟩ := exists_universal
  let test (u index : ℕ) : Bool :=
    V.accept (appCode (encodeTerm .div) u, encodeTerm .bottom, index.unpair.2) ||
      V.accept (queryCode u index.unpair.1, guardCode index.unpair.1, index.unpair.2)
  have hleft := Primrec.unpair.to_comp.comp (Computable.snd : Computable (Prod.snd : ℕ × ℕ → ℕ))
  have hy := Computable.fst.comp hleft
  have hp := Computable.snd.comp hleft
  have htest : Computable₂ test :=
    (Primrec.or.to_comp.comp
      (V.computable.comp ((primrec_appCode.to_comp.comp (Computable.const _)
        Computable.fst).pair ((Computable.const _).pair hp)))
      (V.computable.comp ((primrec_queryCode.to_comp.comp Computable.fst hy).pair
        ((primrec_guardCode.to_comp.comp hy).pair hp)))).to₂
  have henum : REPred fun c : Nat.Partrec.Code => ∃ index, test (encodeTerm (haltTerm U c)) index = true :=
    (re_exists_nat htest).comp (computable_haltTerm U)
  by_contra hex
  apply ComputablePred.halting_problem_not_re 0
  refine henum.of_eq fun c => ⟨?_, ?_⟩
  · rintro ⟨index, hindex⟩
    obtain ⟨y, hycode⟩ := encodeTerm_surjective index.unpair.1
    simp only [test, ← hycode, queryCode_encode, guardCode_encode, Bool.or_eq_true] at hindex
    apply (denoteTerm_div_haltTerm_bot_iff hU c).mp
    rcases hindex with h | h
    · exact (V.sound (u := .app .div (haltTerm U c)) (v := .bottom) h).trans
        Behavior.denote_bottom
    · exact (query_eq_guard_iff _ _).mp (V.sound h)
  · intro hc
    have hbot := (denoteTerm_div_haltTerm_bot_iff hU c).mpr hc
    by_contra hmiss
    apply hex
    refine ⟨haltTerm U c, hbot, ?_, ?_⟩
    · intro p hp'
      exact hmiss ⟨Nat.pair 0 p, by
        simp only [test, Nat.unpair_pair, Bool.or_eq_true]
        exact Or.inl hp'⟩
    · intro y p hp'
      exact hmiss ⟨Nat.pair (encodeTerm y) p, by
        simp [test, queryCode_encode, guardCode_encode, show V.accept (encodeTerm (query (haltTerm U c) y), encodeTerm (guard y), p) = true from hp']⟩

private noncomputable def codeLeafCount (n : ℕ) : ℕ :=
  (Classical.choose (encodeTerm_surjective n)).leafCount

private theorem codeLeafCount_encode (t : Term) : codeLeafCount (encodeTerm t) = t.leafCount := by
  unfold codeLeafCount
  rw [encodeTerm_injective (Classical.choose_spec (encodeTerm_surjective (encodeTerm t)))]

private def leafCountStep (history : List ℕ) : ℕ :=
  if history.length < 3 then 1
  else
    let children := (history.length - 3).unpair
    history[children.1]?.getD 0 + history[children.2]?.getD 0

private theorem primrec_leafCountStep : Primrec leafCountStep := by
  have hlen : Primrec (List.length : List ℕ → ℕ) := Primrec.list_length
  have hp := Primrec.unpair.comp (Primrec.nat_sub.comp hlen (Primrec.const 3))
  have hvalue {f : List ℕ → ℕ} (hf : Primrec f) : Primrec fun h => h[f h]?.getD 0 :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.id hf) (Primrec.const 0)
  exact Primrec.ite (Primrec.nat_lt.comp hlen (Primrec.const 3)) (Primrec.const 1)
    (Primrec.nat_add.comp (hvalue (Primrec.fst.comp hp)) (hvalue (Primrec.snd.comp hp)))

private theorem leafCountStep_correct (n : ℕ) :
    leafCountStep ((List.range n).map codeLeafCount) = codeLeafCount n := by
  obtain ⟨t, rfl⟩ := encodeTerm_surjective n
  cases t with
  | s | k | j => rw [codeLeafCount_encode]; rfl
  | app f x =>
    have hf : encodeTerm f < Nat.pair (encodeTerm f) (encodeTerm x) + 3 := by
      have := Nat.left_le_pair (encodeTerm f) (encodeTerm x)
      omega
    have hx : encodeTerm x < Nat.pair (encodeTerm f) (encodeTerm x) + 3 := by
      have := Nat.right_le_pair (encodeTerm f) (encodeTerm x)
      omega
    have hn : ¬ Nat.pair (encodeTerm f) (encodeTerm x) + 3 < 3 := by omega
    rw [codeLeafCount_encode]
    simp only [leafCountStep, encodeTerm, List.length_map, List.length_range, hn, ite_false,
      Nat.add_sub_cancel, Nat.unpair_pair, List.getElem?_map, List.getElem?_range hf,
      List.getElem?_range hx, Option.map_some, Option.getD_some, codeLeafCount_encode,
      Term.leafCount_app]

private theorem primrec_codeLeafCount : Primrec codeLeafCount := by
  have hs : Primrec₂ fun (_ : Unit) (h : List ℕ) => some (leafCountStep h) :=
    (Primrec.option_some.comp (primrec_leafCountStep.comp Primrec.snd)).to₂
  exact (Primrec.nat_strong_rec (fun (_ : Unit) => codeLeafCount) hs fun _ n => by
    rw [leafCountStep_correct]).comp (Primrec.const ()) Primrec.id

private def codeBound (k : ℕ) : ℕ :=
  Nat.rec 3 (fun _ b => appCode b b + 1) k

private theorem primrec_codeBound : Primrec codeBound :=
  Primrec.nat_rec₁ 3 (Primrec.succ.comp (primrec_appCode.comp Primrec.snd Primrec.snd)).to₂

private theorem encodeTerm_lt_codeBound {t : Term} {k : ℕ} (h : t.leafCount ≤ k) :
    encodeTerm t < codeBound k := by
  induction k generalizing t with
  | zero => have := t.leafCount_pos; omega
  | succ k ih =>
    change encodeTerm t < Nat.pair (codeBound k) (codeBound k) + 3 + 1
    cases t with
    | s | k | j => simp only [encodeTerm]; omega
    | app f x =>
      rw [Term.leafCount_app] at h
      have hf := f.leafCount_pos
      have hx := x.leafCount_pos
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_right
        ((Nat.pair_lt_pair_left _ (ih (t := f) (by omega))).le.trans
          (Nat.pair_lt_pair_right _ (ih (t := x) (by omega))).le) 3)
        (Nat.lt_succ_self _)

private def boundedAny (test : ℕ → Bool) (bound : ℕ) : Bool :=
  Nat.rec false (fun i found => test i || found) bound

private theorem boundedAny_eq_true (test : ℕ → Bool) (bound : ℕ) :
    boundedAny test bound = true ↔ ∃ i < bound, test i = true := by
  induction bound with
  | zero => simp [boundedAny]
  | succ bound ih =>
    change (test bound || boundedAny test bound) = true ↔ _
    rw [Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨bound, by omega, h⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      by_cases he : i = bound
      · exact Or.inl (he ▸ h)
      · exact Or.inr ⟨i, by omega, h⟩

private theorem computable_boundedAny {α : Type*} [Primcodable α] {test : α → ℕ → Bool}
    {bound : α → ℕ} (htest : Computable₂ test) (hbound : Computable bound) :
    Computable fun a => boundedAny (test a) (bound a) :=
  Computable.nat_rec hbound (Computable.const false)
    (Primrec.or.to_comp.comp (htest.comp Computable.fst (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)).to₂

private theorem primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

/-- Leaf count of each queried left-hand term at the hard size for a core. -/
def hardSize (k : ℕ) : ℕ := 2 ^ k + k + overhead

private theorem primrec_hardSize : Primrec hardSize :=
  Primrec.nat_add.comp
    (Primrec.nat_add.comp (primrec_pow.comp (Primrec.const 2) Primrec.id) Primrec.id)
    (Primrec.const _)

private noncomputable def shortSearch (V : Checker) (F : ℕ → ℕ) (u : ℕ) : Bool :=
  let k := codeLeafCount u
  let payloadSize := 2 ^ k
  let proofBound := 2 ^ (F (hardSize k) + 1) - 1
  boundedAny (fun p => V.accept (appCode (encodeTerm .div) u, encodeTerm .top, p) ||
    boundedAny (fun y => (codeLeafCount y == payloadSize) &&
      V.accept (queryCode u y, encodeTerm .top, p)) (codeBound payloadSize)) proofBound

private theorem computable_shortSearch (V : Checker) {F : ℕ → ℕ} (hF : Computable F) :
    Computable (shortSearch V F) := by
  have payload : Computable fun u => 2 ^ codeLeafCount u :=
    primrec_pow.to_comp.comp (Computable.const 2) primrec_codeLeafCount.to_comp
  have hp : Computable fun u => 2 ^ (F (hardSize (codeLeafCount u)) + 1) - 1 :=
    Primrec.nat_sub.to_comp.comp (primrec_pow.to_comp.comp (Computable.const 2)
      (Computable.succ.comp (hF.comp (primrec_hardSize.to_comp.comp
        primrec_codeLeafCount.to_comp)))) (Computable.const 1)
  have hcore : Computable fun a : ℕ × ℕ =>
      V.accept (appCode (encodeTerm .div) a.1, encodeTerm .top, a.2) :=
    V.computable.comp ((primrec_appCode.to_comp.comp (Computable.const _) Computable.fst).pair
      ((Computable.const _).pair Computable.snd))
  have hsize : Computable fun z : (ℕ × ℕ) × ℕ => codeLeafCount z.2 == 2 ^ codeLeafCount z.1.1 :=
    Primrec.beq.to_comp.comp (primrec_codeLeafCount.to_comp.comp Computable.snd)
      (payload.comp (Computable.fst.comp Computable.fst))
  have hquery : Computable fun z : (ℕ × ℕ) × ℕ =>
      V.accept (queryCode z.1.1 z.2, encodeTerm .top, z.1.2) :=
    V.computable.comp ((primrec_queryCode.to_comp.comp
      (Computable.fst.comp Computable.fst) Computable.snd).pair
        ((Computable.const _).pair (Computable.snd.comp Computable.fst)))
  have hsearch := computable_boundedAny (Primrec.and.to_comp.comp hsize hquery).to₂
    (primrec_codeBound.to_comp.comp (payload.comp (Computable.fst : Computable (Prod.fst : ℕ × ℕ → ℕ))))
  exact computable_boundedAny (Primrec.or.to_comp.comp hcore hsearch).to₂ hp

private theorem shortSearch_spec (V : Checker) (F : ℕ → ℕ) (u : Term) :
    shortSearch V F (encodeTerm u) = true ↔
      ∃ p, certificateLength p ≤ F (hardSize u.leafCount) ∧
        (V.Accepts (.app .div u) .top p ∨
          ∃ y : Term, y.leafCount = 2 ^ u.leafCount ∧ V.Accepts (query u y) .top p) := by
  unfold shortSearch
  simp only [codeLeafCount_encode, boundedAny_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, certificateLength_le]
  refine exists_congr fun p => and_congr_right fun _ => or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨y, _, hy, ha⟩
    obtain ⟨t, rfl⟩ := encodeTerm_surjective y
    exact ⟨t, by simpa only [codeLeafCount_encode] using hy,
      by simpa only [Checker.Accepts, queryCode_encode] using ha⟩
  · rintro ⟨y, hy, ha⟩
    exact ⟨encodeTerm y, encodeTerm_lt_codeBound hy.le,
      by simpa only [codeLeafCount_encode] using hy,
      by simpa only [Checker.Accepts, queryCode_encode] using ha⟩

private theorem shortSearch_sound {V : Checker} {F : ℕ → ℕ} {u : Term}
    (h : shortSearch V F (encodeTerm u) = true) :
    denoteTerm (.app .div u) = Top.top := by
  obtain ⟨p, _, h | ⟨y, _, h⟩⟩ := (shortSearch_spec V F u).mp h
  · exact (V.sound h).trans Behavior.denote_top
  · exact (query_eq_top_iff u y).mp (V.sound h)

private theorem computablePred_or {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a => p a ∨ q a := by
  obtain ⟨f, hf, rfl⟩ := ComputablePred.computable_iff.mp hp
  obtain ⟨g, hg, rfl⟩ := ComputablePred.computable_iff.mp hq
  exact ComputablePred.computable_iff.mpr
    ⟨_, Primrec.or.to_comp.comp hf hg, funext fun _ => (Bool.or_eq_true _ _).symm⟩

private theorem computablePred_mem_finset (s : Finset ℕ) :
    ComputablePred fun n => n ∈ s := by
  induction s using Finset.induction_on with
  | empty =>
    exact (ComputablePred.computable_iff.mpr ⟨fun _ => false, Computable.const false, rfl⟩).of_eq
      fun n => by simp
  | insert a s _ ih =>
    have ha : ComputablePred fun n : ℕ => n = a :=
      (Primrec.eq.comp Primrec.id (Primrec.const a)).computablePred
    exact (computablePred_or ha ih).of_eq fun n => Finset.mem_insert.symm

private theorem exists_shortSearch_miss (V : Checker) {F : ℕ → ℕ} (hF : Computable F) (m : ℕ) :
    ∃ u : Term, m < u.leafCount ∧ denoteTerm (.app .div u) = Top.top ∧
      shortSearch V F (encodeTerm u) ≠ true := by
  classical
  let halts (n : ℕ) := ∃ t : Term, encodeTerm t = n ∧ denoteTerm (.app .div t) = Top.top
  let exceptions := (Finset.range (codeBound m)).filter halts
  have hcomp : ComputablePred fun n => shortSearch V F n = true :=
    ComputablePred.computable_iff.mpr ⟨shortSearch V F, computable_shortSearch V hF, rfl⟩
  by_contra hex
  apply no_computable_div_decider
  refine (computablePred_or hcomp (computablePred_mem_finset exceptions)).of_eq fun n => ⟨?_, ?_⟩
  · rintro (h | h)
    · obtain ⟨u, rfl⟩ := encodeTerm_surjective n
      exact ⟨u, rfl, shortSearch_sound h⟩
    · exact (Finset.mem_filter.mp h).2
  · rintro ⟨u, rfl, hu⟩
    by_cases h : shortSearch V F (encodeTerm u) = true
    · exact Or.inl h
    · have hsize : u.leafCount ≤ m := Nat.le_of_not_gt fun hsize => hex ⟨u, hsize, hu, h⟩
      exact Or.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (encodeTerm_lt_codeBound hsize), u, rfl, hu⟩)

/-- All accepted certificates of the written equation exceed the given bit bound. -/
def Checker.NoShortCertificate (V : Checker) (bound : ℕ) (u v : Term) : Prop :=
  ∀ p, V.Accepts u v p → bound < certificateLength p

/-- Arbitrarily large halting cores and their whole query layer exceed the
certificate bound. Coverage of the equations is a separate hypothesis. -/
theorem exists_hard_family_above (V : Checker) {F : ℕ → ℕ} (hF : Computable F) (m : ℕ) :
    ∃ u : Term, m < u.leafCount ∧ denoteTerm (.app .div u) = Top.top ∧
      V.NoShortCertificate (F (hardSize u.leafCount)) (.app .div u) .top ∧
      ∀ y : Term, y.leafCount = 2 ^ u.leafCount →
        V.NoShortCertificate (F (hardSize u.leafCount)) (query u y) .top := by
  obtain ⟨u, hm, hu, hmiss⟩ := exists_shortSearch_miss V hF m
  refine ⟨u, hm, hu, ?_, ?_⟩
  · intro p hp
    exact Nat.lt_of_not_ge fun h => hmiss ((shortSearch_spec V F u).mpr ⟨p, h, Or.inl hp⟩)
  · intro y hy p hp
    exact Nat.lt_of_not_ge fun h => hmiss ((shortSearch_spec V F u).mpr ⟨p, h, Or.inr ⟨y, hy, hp⟩⟩)

/-- The checker has some certificate for each halting core and its guarded equations. -/
def Checker.CoversHalting (V : Checker) : Prop :=
  ∀ u : Term, denoteTerm (.app .div u) = Top.top →
    (∃ p, V.Accepts (.app .div u) .top p) ∧
      ∀ y : Term, ∃ p, V.Accepts (query u y) .top p

/-- Having an accepted certificate and having no short one are independent conditions. -/
def Checker.HasLongProof (V : Checker) (bound : ℕ) (u v : Term) : Prop :=
  V.NoShortCertificate bound u v ∧ ∃ p, V.Accepts u v p

theorem Checker.hasLongProof_iff_shortest {V : Checker} {bound : ℕ} {u v : Term} :
    V.HasLongProof bound u v ↔
      ∃ p, V.Accepts u v p ∧ bound < certificateLength p ∧
        ∀ q, V.Accepts u v q → certificateLength p ≤ certificateLength q := by
  classical
  constructor
  · rintro ⟨hshort, p, hp⟩
    have hex : ∃ length, ∃ q, V.Accepts u v q ∧ certificateLength q = length :=
      ⟨certificateLength p, p, hp, rfl⟩
    obtain ⟨q, hq, hlen⟩ := Nat.find_spec hex
    refine ⟨q, hq, hshort q hq, fun r hr => ?_⟩
    rw [hlen]
    exact Nat.find_min' hex ⟨r, hr, rfl⟩
  · rintro ⟨p, hp, hlong, hmin⟩
    exact ⟨fun q hq => hlong.trans_le (hmin q hq), p, hp⟩

/-- With coverage, the shortest certificate of each equation exists and exceeds
the bound at arbitrarily large core sizes. -/
theorem exists_long_proof_family_above (V : Checker) (hcover : V.CoversHalting)
    {F : ℕ → ℕ} (hF : Computable F) (m : ℕ) :
    ∃ u : Term, m < u.leafCount ∧ denoteTerm (.app .div u) = Top.top ∧
      V.HasLongProof (F (hardSize u.leafCount)) (.app .div u) .top ∧
      ∀ y : Term, y.leafCount = 2 ^ u.leafCount →
        V.HasLongProof (F (hardSize u.leafCount)) (query u y) .top := by
  obtain ⟨u, hm, hu, hcore, hquery⟩ := exists_hard_family_above V hF m
  exact ⟨u, hm, hu, ⟨hcore, (hcover u hu).1⟩, fun y hy => ⟨hquery y hy, (hcover u hu).2 y⟩⟩

/-- Distinct left-hand terms obtained from one core and all payloads in a layer.
The index `j` represents payloads with `j + 1` leaves. -/
def queryLayer (u : Term) (j : ℕ) : Finset Term :=
  (rawShell j).map ⟨query u, query_injective u⟩

theorem mem_queryLayer {u t : Term} {j : ℕ} :
    t ∈ queryLayer u j ↔ ∃ y : Term, y.leafCount = j + 1 ∧ query u y = t := by
  simp only [queryLayer, Finset.mem_map, mem_rawShell_iff, Function.Embedding.coeFn_mk]

theorem queryLayer_card (u : Term) (j : ℕ) :
    (queryLayer u j).card = catalan j * 3 ^ (j + 1) := by
  rw [queryLayer, Finset.card_map, rawShell_card]

theorem queryLayer_subset_rawShell (u : Term) (j : ℕ) :
    queryLayer u j ⊆ rawShell (j + (u.leafCount + overhead)) := by
  intro t ht
  obtain ⟨y, hy, rfl⟩ := mem_queryLayer.mp ht
  rw [mem_rawShell_iff, query_leafCount, hy]
  ac_rfl

private theorem catalan_succ_le (j : ℕ) : catalan (j + 1) ≤ 4 * catalan j := by
  have h := Nat.succ_mul_centralBinom_succ j
  rw [← succ_mul_catalan_eq_centralBinom (j + 1), ← succ_mul_catalan_eq_centralBinom j] at h
  have heq : (j + 1) * ((j + 2) * catalan (j + 1)) =
      (j + 1) * (2 * (2 * j + 1) * catalan j) := by
    calc
      _ = 2 * (2 * j + 1) * ((j + 1) * catalan j) := h
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left (c := j + 2) _ (by omega)
  calc
    _ = 2 * (2 * j + 1) * catalan j := Nat.eq_of_mul_eq_mul_left (by omega) heq
    _ ≤ (j + 2) * (4 * catalan j) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)

theorem rawShell_card_add_le (j d : ℕ) :
    (rawShell (j + d)).card ≤ 12 ^ d * (rawShell j).card := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hs (i : ℕ) : (rawShell (i + 1)).card ≤ 12 * (rawShell i).card := by
      rw [rawShell_card, rawShell_card, pow_succ' 3 (i + 1)]
      calc
        _ ≤ (4 * catalan i) * (3 * 3 ^ (i + 1)) :=
          Nat.mul_le_mul_right _ (catalan_succ_le i)
        _ = _ := by ring
    calc
      (rawShell (j + (d + 1))).card ≤ 12 * (rawShell (j + d)).card := hs (j + d)
      _ ≤ 12 * (12 ^ d * (rawShell j).card) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ']; ring

/-- The density is measured among raw left-hand terms, with no quotient by behavior. -/
theorem queryLayer_density (u : Term) (j : ℕ) :
    (rawShell (j + (u.leafCount + overhead))).card ≤
      12 ^ (u.leafCount + overhead) * (queryLayer u j).card := by
  rw [queryLayer_card, ← rawShell_card]
  exact rawShell_card_add_le j (u.leafCount + overhead)

/-- A fixed core gives a constant fraction on every layer, together with its
specified guarded right-hand terms and absence of certificates. -/
theorem exists_uncertified_density (V : Checker) :
    ∃ u : Term, denoteTerm (.app .div u) = Bot.bot ∧
      (∀ p, ¬ V.Accepts (.app .div u) .bottom p) ∧
      ∀ j, (rawShell (j + (u.leafCount + overhead))).card ≤
          12 ^ (u.leafCount + overhead) * (queryLayer u j).card ∧
        ∀ t ∈ queryLayer u j, ∃ y : Term, t = query u y ∧
          denoteTerm t = denoteTerm (guard y) ∧ ∀ p, ¬ V.Accepts t (guard y) p := by
  obtain ⟨u, hu, hcore, hfam⟩ := exists_uncertified_family V
  refine ⟨u, hu, hcore, fun j => ⟨queryLayer_density u j, ?_⟩⟩
  intro t ht
  obtain ⟨y, _, rfl⟩ := mem_queryLayer.mp ht
  exact ⟨y, rfl, (query_eq_guard_iff u y).mpr hu, hfam y⟩

/-- The guard preserves all distinctions between payload behaviors. -/
theorem denote_eq_of_guard_eq {x y : Term}
    (h : denoteTerm (guard x) = denoteTerm (guard y)) : denoteTerm x = denoteTerm y :=
  (pairBehavior_inj (a₁ := denoteTerm .k) (a₂ := denoteTerm .k) h).2

private noncomputable def minimalPayload (c : RepresentedBehavior) : Term :=
  Classical.choose (exists_minLeafCount_rep c.2)

private theorem minimalPayload_spec (c : RepresentedBehavior) :
    denoteTerm (minimalPayload c) = c.1 ∧ (minimalPayload c).leafCount = minLeafCount c.1 :=
  Classical.choose_spec (exists_minLeafCount_rep c.2)

private noncomputable def queryBehavior (u : Term) (c : RepresentedBehavior) :
    RepresentedBehavior :=
  ⟨denoteTerm (query u (minimalPayload c)), ⟨query u (minimalPayload c), rfl⟩⟩

private theorem queryBehavior_injective {u : Term}
    (hu : denoteTerm (.app .div u) = Bot.bot) : Function.Injective (queryBehavior u) := by
  intro c d h
  apply Subtype.ext
  rw [← (minimalPayload_spec c).1, ← (minimalPayload_spec d).1]
  apply denote_eq_of_guard_eq
  exact ((query_eq_guard_iff u _).mpr hu).symm.trans
    ((congrArg Subtype.val h).trans ((query_eq_guard_iff u _).mpr hu))

/-- For each payload radius, a divergent core gives as many distinct
query behaviors as there are payload behaviors in the entire ball. -/
theorem exists_divergent_quotient_family {u : Term}
    (hu : denoteTerm (.app .div u) = Bot.bot) (n : ℕ) :
    ∃ S : Finset RepresentedBehavior, S ⊆ cumClassFinset (n + (u.leafCount + overhead)) ∧
      S.card = cumClassCount n ∧
      ∀ c ∈ S, ∃ y : Term, c.1 = denoteTerm (query u y) ∧ y.leafCount ≤ n := by
  classical
  let S := (cumClassFinset n).image (queryBehavior u)
  refine ⟨S, ?_, Finset.card_image_of_injective _ (queryBehavior_injective hu), ?_⟩
  · intro c hc
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hc
    have hbsize := mem_cumClassFinset_iff.mp hb
    apply mem_cumClassFinset_iff.mpr
    apply (minLeafCount_le (t := query u (minimalPayload b)) rfl).trans
    rw [query_leafCount, (minimalPayload_spec b).2]
    omega
  · intro c hc
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨minimalPayload b, rfl, (minimalPayload_spec b).2.trans_le (mem_cumClassFinset_iff.mp hb)⟩

/-- For a fixed overhead, the cumulative quotient count cannot grow faster
than the indicated constant factor at every sufficiently large radius. -/
theorem exists_cumClassCount_shift_le (d minimum : ℕ) :
    ∃ n > minimum, cumClassCount (n + d) ≤ 12 ^ d * cumClassCount n := by
  by_cases hd : d = 0
  · exact ⟨minimum + 1, by omega, by simp [hd]⟩
  let start := minimum + 1
  let b : ℝ := 23 / 2
  let Q (n : ℕ) : ℝ := cumClassCount n
  have hstart : 0 < Q start := by
    change 0 < (cumClassCount start : ℝ)
    exact_mod_cast cumClassCount_pos (show 1 ≤ start by dsimp [start]; omega)
  have hb : 0 < b := by norm_num [b]
  have hratio : 1 < (12 : ℝ) ^ d / b ^ d := by
    apply (lt_div_iff₀ (pow_pos hb d)).mpr
    rw [one_mul]
    exact pow_lt_pow_left₀ (by norm_num [b]) hb.le (Nat.pos_of_ne_zero hd).ne'
  by_contra hex
  have hstep (n : ℕ) (hn : minimum < n) : (12 : ℝ) ^ d * Q n ≤ Q (n + d) := by
    have h : 12 ^ d * cumClassCount n < cumClassCount (n + d) :=
      lt_of_not_ge fun h => hex ⟨n, hn, h⟩
    change (12 : ℝ) ^ d * (cumClassCount n : ℝ) ≤ cumClassCount (n + d)
    exact_mod_cast h.le
  have hiter (i : ℕ) : ((12 : ℝ) ^ d) ^ i * Q start ≤ Q (start + i * d) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', mul_assoc, Nat.succ_mul, ← Nat.add_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans
        (hstep _ (by dsimp [start]; omega))
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (b ^ start / Q start) hratio
  have hlarge : b ^ start * (b ^ d) ^ i < ((12 : ℝ) ^ d) ^ i * Q start := by
    have hi' : b ^ start / Q start < ((12 : ℝ) ^ d / b ^ d) ^ i := hi
    rw [div_pow ((12 : ℝ) ^ d) (b ^ d)] at hi'
    have h := (div_lt_iff₀ hstart).mp hi'
    rw [div_mul_eq_mul_div] at h
    exact (lt_div_iff₀ (by positivity)).mp h
  have hub : Q (start + i * d) ≤ b ^ start * (b ^ d) ^ i := by
    calc
      _ ≤ (1 / 2 : ℝ) * b ^ (start + i * d) :=
        cumClassCount_le_half_pow _
      _ ≤ b ^ (start + i * d) := by nlinarith [pow_nonneg hb.le (start + i * d)]
      _ = _ := by rw [pow_add, Nat.mul_comm i d, pow_mul]
  exact (not_lt_of_ge ((hiter i).trans hub)) hlarge

/-- One divergent core gives a constant positive fraction of distinct
query behaviors at arbitrarily large cumulative radii. The specified
written equation for each behavior has no accepted certificate. -/
theorem exists_uncertified_quotient_density (V : Checker) :
    ∃ u : Term, denoteTerm (.app .div u) = Bot.bot ∧
      (∀ p, ¬ V.Accepts (.app .div u) .bottom p) ∧
      ∀ minimum, ∃ n > minimum, ∃ S : Finset RepresentedBehavior,
        S ⊆ cumClassFinset (n + (u.leafCount + overhead)) ∧
        S.card = cumClassCount n ∧
        cumClassCount (n + (u.leafCount + overhead)) ≤ 12 ^ (u.leafCount + overhead) * S.card ∧
        ∀ c ∈ S, ∃ y : Term, c.1 = denoteTerm (query u y) ∧ y.leafCount ≤ n ∧
          c.1 = denoteTerm (guard y) ∧ ∀ p, ¬ V.Accepts (query u y) (guard y) p := by
  obtain ⟨u, hu, hcore, hfam⟩ := exists_uncertified_family V
  refine ⟨u, hu, hcore, fun minimum => ?_⟩
  obtain ⟨n, hn, hcount⟩ := exists_cumClassCount_shift_le (u.leafCount + overhead) minimum
  obtain ⟨S, hsub, hcard, hqueries⟩ := exists_divergent_quotient_family hu n
  refine ⟨n, hn, S, hsub, hcard, hcard ▸ hcount, ?_⟩
  intro c hc
  obtain ⟨y, hy, hsize⟩ := hqueries c hc
  exact ⟨y, hy, hsize, hy.trans ((query_eq_guard_iff u y).mpr hu), hfam y⟩

private theorem hardSize_sub_one (k : ℕ) :
    hardSize k - 1 = (2 ^ k - 1) + (k + overhead) := by
  have hp : 0 < 2 ^ k := by positivity
  unfold hardSize
  omega

/-- The exact per-core density bound gives a polynomial denominator at hard sizes. -/
theorem hard_queryLayer_density (u : Term) :
    (rawShell (hardSize u.leafCount - 1)).card ≤
      (12 ^ overhead * hardSize u.leafCount ^ 4) *
        (queryLayer u (2 ^ u.leafCount - 1)).card := by
  rw [hardSize_sub_one]
  refine (queryLayer_density u (2 ^ u.leafCount - 1)).trans (Nat.mul_le_mul_right _ ?_)
  rw [pow_add, mul_comm (12 ^ u.leafCount)]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ (2 ^ 4) ^ u.leafCount := Nat.pow_le_pow_left (by decide) _
    _ = (2 ^ u.leafCount) ^ 4 := by simp only [← pow_mul, Nat.mul_comm 4 u.leafCount]
    _ ≤ hardSize u.leafCount ^ 4 := by
      apply Nat.pow_le_pow_left
      unfold hardSize
      omega

/-- At arbitrarily large written sizes, an inverse-polynomial fraction of
raw left-hand terms has finite but long shortest proofs against the fixed
right-hand term `Term.top`. The shared core equation is also hard. -/
theorem exists_long_proof_density (V : Checker) (hcover : V.CoversHalting)
    {F : ℕ → ℕ} (hF : Computable F) (minimum : ℕ) :
    ∃ (n : ℕ) (u : Term), minimum < n ∧ n = hardSize u.leafCount ∧
      V.HasLongProof (F n) (.app .div u) .top ∧
      queryLayer u (2 ^ u.leafCount - 1) ⊆ rawShell (n - 1) ∧
      (rawShell (n - 1)).card ≤
        (12 ^ overhead * n ^ 4) * (queryLayer u (2 ^ u.leafCount - 1)).card ∧
      ∀ t ∈ queryLayer u (2 ^ u.leafCount - 1),
        denoteTerm t = denoteTerm .top ∧ V.HasLongProof (F n) t .top := by
  obtain ⟨u, hm, hu, hcore, hfam⟩ := exists_long_proof_family_above V hcover hF minimum
  refine ⟨hardSize u.leafCount, u, ?_, rfl, hcore, ?_, hard_queryLayer_density u, ?_⟩
  · have hp : 0 < (2 : ℕ) ^ u.leafCount := by positivity
    unfold hardSize
    omega
  · rw [hardSize_sub_one]
    exact queryLayer_subset_rawShell u _
  · intro t ht
    obtain ⟨y, hy, rfl⟩ := mem_queryLayer.mp ht
    have hp : 0 < 2 ^ u.leafCount := by positivity
    exact ⟨(query_eq_top_iff u y).mpr hu, hfam y (by omega)⟩

/-- Covering an entire layer by exact written-equation lookup requires
one distinct cache record per payload, regardless of the right-hand sides. -/
theorem queryLayer_card_le_exactMatch (u : Term) (j : ℕ) (right : Term → Term)
    (cache : Finset (Term × Term))
    (h : ∀ y ∈ rawShell j, (query u y, right y) ∈ cache) :
    (queryLayer u j).card ≤ cache.card := by
  let entry : Term ↪ Term × Term :=
    ⟨fun y => (query u y, right y), fun _ _ he => query_injective u (congrArg Prod.fst he)⟩
  have hsub : (rawShell j).map entry ⊆ cache := by
    intro record hrecord
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hrecord
    exact h y hy
  simpa only [queryLayer, Finset.card_map] using Finset.card_le_card hsub

/-- One imported equality suffices for every payload if the background
derivation already supplies the corresponding join identity. -/
theorem derives_query_of_import (A : Atlas) {u v : Term}
    (h : denoteTerm (.app .div u) = denoteTerm v) {y right : Term}
    (hbase : DerivesEq A.pos (.join v (guard y)) right) :
    DerivesEq (A.merge (Atlas.ofEq h)).pos (query u y) right := by
  let F := (A.merge (Atlas.ofEq h)).pos
  have hcore : DerivesEq F (.app .div u) v :=
    ⟨.base (Or.inr (Or.inl rfl)), .base (Or.inr (Or.inr rfl))⟩
  have hcongr := ((DerivesEq.refl F .j).app hcore).app (DerivesEq.refl F (guard y))
  exact hcongr.trans ⟨hbase.1.mono (fun _ hp => Or.inl hp), hbase.2.mono (fun _ hp => Or.inl hp)⟩

/-- A single instance per property and one bridge per additional library.
Index zero names the reference implementation. -/
def libraryRecords {k m : ℕ} (implementation : Fin (k + 1) → Term)
    (property : Fin m → Expr Unit × Expr Unit) : Finset (Term × Term) :=
  (Finset.univ.image fun i : Fin k => (implementation i.succ, implementation 0)) ∪
    (Finset.univ.image fun j : Fin m =>
      (Expr.eval (fun _ => implementation 0) (property j).1,
        Expr.eval (fun _ => implementation 0) (property j).2))

theorem libraryRecords_card_le {k m : ℕ} (implementation : Fin (k + 1) → Term)
    (property : Fin m → Expr Unit × Expr Unit) :
    (libraryRecords implementation property).card ≤ k + m := by
  unfold libraryRecords
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add
    (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp)))

private theorem derivesEq_eval {F : Set (Term × Term)} {α : Type} {env₁ env₂ : α → Term}
    (h : ∀ a, DerivesEq F (env₁ a) (env₂ a)) (e : Expr α) :
    DerivesEq F (e.eval env₁) (e.eval env₂) := by
  induction e with
  | var a => exact h a
  | const t => exact DerivesEq.refl F t
  | app f x ihf ihx => exact ihf.app ihx

/-- Treat each stored equation as two directed facts. The bridges suffice to
transport a property across any two implementation names, including when the
expression mentions its implementation more than once. -/
theorem derives_library_property {k m : ℕ} (implementation : Fin (k + 1) → Term)
    (property : Fin m → Expr Unit × Expr Unit) (i i' : Fin (k + 1)) (j : Fin m) :
    let records := libraryRecords implementation property
    let F : Set (Term × Term) := {p | p ∈ records ∨ p.swap ∈ records}
    DerivesEq F (Expr.eval (fun _ => implementation i) (property j).1)
      (Expr.eval (fun _ => implementation i') (property j).2) := by
  dsimp only
  let records := libraryRecords implementation property
  let F : Set (Term × Term) := {p | p ∈ records ∨ p.swap ∈ records}
  have base {u v : Term} (h : (u, v) ∈ records) : DerivesEq F u v :=
    ⟨.base (Or.inl h), .base (Or.inr h)⟩
  have bridge (l : Fin (k + 1)) : DerivesEq F (implementation l) (implementation 0) := by
    refine Fin.cases (DerivesEq.refl _ _) (fun l => base ?_) l
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩)
  have hproperty : DerivesEq F (Expr.eval (fun _ => implementation 0) (property j).1)
      (Expr.eval (fun _ => implementation 0) (property j).2) :=
    base (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
  exact (derivesEq_eval (fun _ => bridge i) _).trans
    (hproperty.trans (derivesEq_eval (fun _ => (bridge i').symm) _))

end Hstar.EGraph.ProofComplexity
