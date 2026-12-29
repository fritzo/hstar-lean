module

public import Hstar.Pomagma.CompletedZ2
public import Hstar.Oracle.ShallowArithmetic
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.CombinatorEquations
import Hstar.Pomagma.Types

/-! # Full Z2 correspondence for the `z2.theory` source calculus

Certifies that any predicate `V : Completion → Prop` closed under the exact
`z2.theory` rules (using the named combinators in `Hstar.Pomagma.CompletedZ2`)
satisfies `Shallow.Basis.concrete.Closed V`, and hence interprets every proof
in full classical second-order arithmetic (`Hstar.Power.Deriv .full`).
-/

public noncomputable section

namespace Hstar.Pomagma.Z2Correspondence

open Hstar Hstar.Observation Hstar.Observation.Completion Hstar.ClosedLambda
open Hstar.Observation.Completion.Shallow
open Hstar.Pomagma.CompletedZ2

local notation "BOT" => embed (Bot.bot : Behavior)
local notation "I" => embed (Algebra.denote Term.identity : Behavior)
local notation "K" => embed (Algebra.denote Term.k : Behavior)
local notation "B" => embed (Algebra.denote Term.b : Behavior)
local notation "C" => embed (Algebra.denote Term.c : Behavior)
local notation "S" => embed (Algebra.denote Term.s : Behavior)
local notation "PAIR" => embed (Algebra.denote Term.pair : Behavior)
local notation "INR" => embed (Algebra.denote Term.inr : Behavior)
local notation "CB" => embed (Behavior.app (Algebra.denote Term.c) (Algebra.denote Term.b))
local notation "SUBS(" f ", " g ")" => app (app S f) g

/-- Exact closure conditions matching the foundational rules of `z2.theory`. -/
structure SourceClosed (V : Completion → Prop) : Prop where
  order_in : ∀ p q, p ≤ q → V (comp K SUBS(comp PAIR p, q))
  order_out : ∀ p q, V (comp K SUBS(comp PAIR p, q)) → p ≤ q
  nat_in : ∀ p q, app Z2NATGUARD p ≤ app Z2NATGUARD q →
    V (app Z2ALLN (comp K SUBS(comp PAIR (comp p Z2HD), comp q Z2HD)))
  nat_out : ∀ p q, V (app Z2ALLN (comp K SUBS(comp PAIR (comp p Z2HD), comp q Z2HD))) →
    app Z2NATGUARD p ≤ app Z2NATGUARD q
  form_atom : ∀ p q, V SUBS(comp PAIR (comp K SUBS(comp PAIR p, q)),
    comp K SUBS(comp PAIR p, q))
  form_imp : ∀ a b, V SUBS(comp PAIR a, a) → V SUBS(comp PAIR b, b) →
    V SUBS(comp PAIR SUBS(comp PAIR a, b), SUBS(comp PAIR a, b))
  form_all : ∀ a, V SUBS(comp PAIR a, a) → V SUBS(comp PAIR (app Z2ALL a), app Z2ALL a)
  sub : ∀ a s, V a → V (comp a s)
  mp : ∀ a b, V a → V SUBS(comp PAIR a, b) → V b
  k_ax : ∀ a b, V SUBS(comp PAIR a, a) → V SUBS(comp PAIR b, b) →
    V SUBS(comp PAIR a, SUBS(comp PAIR b, a))
  s_ax : ∀ a w, V SUBS(comp PAIR a, a) →
    V SUBS(comp PAIR (comp Z2HD w), comp Z2HD w) →
    V SUBS(comp PAIR (comp Z2TL w), comp Z2TL w) →
    V SUBS(comp PAIR SUBS(comp PAIR a, SUBS(comp PAIR (comp Z2HD w), comp Z2TL w)),
      SUBS(comp PAIR SUBS(comp PAIR a, comp Z2HD w), SUBS(comp PAIR a, comp Z2TL w)))
  dne : ∀ a, V SUBS(comp PAIR a, a) → V SUBS(comp PAIR (app Z2NEG (app Z2NEG a)), a)
  gen : ∀ a, V a → V (app Z2ALL a)
  inst : ∀ a t, V SUBS(comp PAIR a, a) →
    V SUBS(comp PAIR (app Z2ALL a), comp a SUBS(comp PAIR t, I))
  vac : ∀ a, V SUBS(comp PAIR a, a) → V SUBS(comp PAIR a, app Z2ALL (comp a Z2TL))
  dist_all : ∀ a b, V SUBS(comp PAIR a, a) → V SUBS(comp PAIR b, b) →
    V SUBS(comp PAIR (app Z2ALL SUBS(comp PAIR a, b)),
      SUBS(comp PAIR (app Z2ALL a), app Z2ALL b))
  leibniz : ∀ a w, V SUBS(comp PAIR a, a) →
    V SUBS(comp PAIR (comp Z2EQ w),
      SUBS(comp PAIR (comp a SUBS(comp PAIR (comp Z2HD w), I)),
        comp a SUBS(comp PAIR (comp Z2TL w), I)))
  comprehension : ∀ a, V SUBS(comp PAIR a, a) →
    V (app Z2EXISTS (app Z2ALLN (app (app Z2CONJ
      SUBS(comp PAIR (comp K SUBS(comp PAIR SUBS(comp Z2HD Z2TL, Z2HD), app K BOT)),
        comp a SUBS(comp PAIR Z2HD, comp Z2TL Z2TL)))
      SUBS(comp PAIR (comp a SUBS(comp PAIR Z2HD, comp Z2TL Z2TL)),
        comp K SUBS(comp PAIR SUBS(comp Z2HD Z2TL, Z2HD), app K BOT)))))
  set_induct : V (app Z2ALL SUBS(comp PAIR
    (comp K SUBS(comp PAIR SUBS(Z2HD, app K K), app K BOT)),
    SUBS(comp PAIR
      (app Z2ALLN SUBS(comp PAIR
        (comp K SUBS(comp PAIR SUBS(comp Z2HD Z2TL, Z2HD), app K BOT)),
        comp K SUBS(comp PAIR SUBS(comp Z2HD Z2TL, comp INR Z2HD), app K BOT))),
      app Z2ALLN (comp K SUBS(comp PAIR SUBS(comp Z2HD Z2TL, Z2HD), app K BOT)))))
  num_zero : V (comp Z2ISNUM (app K K))
  num_succ : V (app Z2ALLN (comp Z2ISNUM (comp INR Z2HD)))
  num_add : V (app Z2ALLN (app Z2ALLN (comp Z2ISNUM SUBS(comp Z2ADD (comp Z2HD Z2TL), Z2HD))))
  num_mul : V (app Z2ALLN (app Z2ALLN (comp Z2ISNUM SUBS(comp Z2MUL (comp Z2HD Z2TL), Z2HD))))
  disjoint : V (app Z2ALLN (app Z2NEG (comp Z2EQ SUBS(comp PAIR (comp INR Z2HD), app K K))))
  injective : V (app Z2ALLN (app Z2ALLN SUBS(comp PAIR
    (comp Z2EQ SUBS(comp PAIR (comp INR (comp Z2HD Z2TL)), comp INR Z2HD)),
    comp Z2EQ SUBS(comp PAIR (comp Z2HD Z2TL), Z2HD))))
  add_zero : V (app Z2ALLN (comp Z2EQ SUBS(comp PAIR SUBS(comp Z2ADD Z2HD, app K K), Z2HD)))
  add_succ : V (app Z2ALLN (app Z2ALLN (comp Z2EQ SUBS(comp PAIR
    SUBS(comp Z2ADD (comp Z2HD Z2TL), comp INR Z2HD),
    comp INR SUBS(comp Z2ADD (comp Z2HD Z2TL), Z2HD)))))
  mul_zero : V (app Z2ALLN (comp Z2EQ SUBS(comp PAIR SUBS(comp Z2MUL Z2HD, app K K), app K K)))
  mul_succ : V (app Z2ALLN (app Z2ALLN (comp Z2EQ SUBS(comp PAIR
    SUBS(comp Z2MUL (comp Z2HD Z2TL), comp INR Z2HD),
    SUBS(comp Z2ADD SUBS(comp Z2MUL (comp Z2HD Z2TL), Z2HD), comp Z2HD Z2TL)))))

/-- Soundness: `Z2VALID` satisfies every `z2.theory` rule. -/
theorem SourceClosed.valid : SourceClosed Z2VALID where
  order_in := fun _ _ => z2_order_in
  order_out := fun _ _ => z2_order_out
  nat_in := fun _ _ => z2_nat_in
  nat_out := fun _ _ => z2_nat_out
  form_atom := z2_form_atom
  form_imp := fun _ _ => z2_form_imp
  form_all := fun _ => z2_form_all
  sub := fun _ s => z2_sub s
  mp := fun _ _ => z2_mp
  k_ax := fun _ _ => z2_k_ax
  s_ax := fun _ _ => z2_s_ax
  dne := fun _ => z2_dne
  gen := fun _ => z2_gen
  inst := fun _ t => z2_inst t
  vac := fun _ => z2_vac
  dist_all := fun _ _ => z2_dist_all
  leibniz := fun _ w => z2_leibniz w
  comprehension := fun _ => z2_comprehension
  set_induct := z2_set_induct
  num_zero := z2_num_zero
  num_succ := z2_num_succ
  num_add := z2_num_add
  num_mul := z2_num_mul
  disjoint := z2_disjoint
  injective := z2_injective
  add_zero := z2_add_zero
  add_succ := z2_add_succ
  mul_zero := z2_mul_zero
  mul_succ := z2_mul_succ

private theorem b_apply (f g x : Completion) : app (app (app B f) g) x = app f (app g x) :=
  Completion.comp_apply f g x

private theorem cb_apply (f g x : Completion) : app (app (app CB f) g) x = app g (app f x) := by
  approximate_completion
  rw [Behavior.cb_app, Behavior.comp_apply]

private theorem comp_embed (a b : Behavior) :
    comp (embed a) (embed b) = embed (Algebra.comp a b) := by
  change app (app B (embed a)) (embed b) = embed (Algebra.comp a b)
  rw [app_embed, app_embed]
  rfl

private theorem unc_eq : Z2UNC = Basis.concrete.unc := by
  rw [z2unc_def]
  apply ext_app; intro p; apply ext_app; intro e; apply ext_app; intro x
  rw [Completion.comp_apply, cb_apply, b_apply, Completion.tran_apply]
  exact (Cut.OpenModel.body_at p e x).symm

private theorem ssucc_eq : Z2SSUCC = embed PartrecCompiler.strictSucc := by
  rw [z2ssucc_def]
  apply ext_app; intro m
  simp only [Completion.subs_apply, Completion.identity_apply, Completion.comp_apply]
  approximate_completion
  exact (PartrecCompiler.strictSucc_apply _).symm

private theorem rec_eq : Z2REC = embed PartrecCompiler.recC := by
  rw [z2rec_def]
  apply ext_app; intro z; apply ext_app; intro s
  rw [Completion.comp_apply, b_apply, Completion.comp_apply, cb_apply, Completion.comp_apply]
  approximate_completion
  apply Behavior.ext; intro n
  rw [PartrecCompiler.recC_apply, Behavior.leastFixedPoint_apply]
  congr 1; apply congrArg Behavior.fixed
  apply Behavior.ext; intro r; apply Behavior.ext; intro m
  simp only [Behavior.comp_apply, Behavior.b_eval, Behavior.tran_apply, Behavior.identity_apply]
  symm
  unfold PartrecCompiler.recStep
  beta
  congr 1
  apply Behavior.ext; intro u
  change Behavior.app (Behavior.app (Behavior.app PartrecCompiler.recK _) _) u = _
  unfold PartrecCompiler.recK
  beta
  exact (Behavior.subs_apply _ _ _).symm

private theorem add_eq : Z2ADD = Basis.concrete.add := by
  change Z2ADD = embed PartrecCompiler.addC
  rw [z2add_def, rec_eq, ssucc_eq]
  apply ext_app; intro a; apply ext_app; intro b
  rw [Completion.tran_apply, Completion.tran_apply]
  approximate_completion
  symm
  unfold PartrecCompiler.addC
  beta

private theorem mul_eq : Z2MUL = Basis.concrete.mul := by
  change Z2MUL = embed PartrecCompiler.mulC
  rw [z2mul_def, rec_eq, add_eq]
  change app C (comp (app (embed PartrecCompiler.recC) K)
    (comp K (embed PartrecCompiler.addC))) = embed PartrecCompiler.mulC
  apply ext_app; intro a; apply ext_app; intro b
  rw [Completion.tran_apply, Completion.comp_apply, Completion.comp_apply]
  approximate_completion
  symm
  unfold PartrecCompiler.mulC
  beta

private theorem maybe_eq : Z2MAYBE = embed Behavior.maybeCast := by
  rw [z2maybe_def]
  have hraw : Behavior.app Behavior.aConstructor (Behavior.app GenericTypes.genStep0
      (Behavior.app GenericTypes.genStep1 (Algebra.denote .k))) = Behavior.rawMaaybe := by
    change Behavior.app Behavior.aConstructor _ =
      Behavior.app Behavior.aConstructor (Algebra.denote .maaybeTransport)
    congr 1
    apply Behavior.ext; intro r; apply Behavior.ext; intro s
    apply Behavior.ext; intro f; apply Behavior.ext; intro x; apply Behavior.ext; intro y
    change Behavior.app (Behavior.app (Behavior.app
      (Hereditary.inst (Behavior.app GenericTypes.genStep0
        (Behavior.app GenericTypes.genStep1 (Algebra.denote .k))) r s) f) x) y =
      Behavior.app (Behavior.app (Behavior.app (Behavior.maaybeTransport r s) f) x) y
    simp only [GenericTypes.genStep0, GenericTypes.genStep1, GenericTypes.generatorArrow_apply,
      TypeConstruction.arrow_apply, Hereditary.inst,
      Behavior.falseSelector_apply, Behavior.k_apply, Behavior.maaybeTransport_apply]
    rfl
  simp only [app_embed, comp_embed, hraw]
  exact congrArg embed Behavior.maybeCast_eq_p.symm

private theorem num_eq : Z2NUM = Basis.concrete.natCast := by
  rw [z2num_def, maybe_eq]
  simp only [app_embed, comp_embed]
  apply congrArg embed
  change _ = TestingLogic.Testable.natType
  rw [TestingLogic.Testable.natType, TestingLogic.Testable.natTypeStep]
  rw [TypeConstruction.closureFixedPoint_apply]
  congr 1; apply congrArg (Algebra.comp (Behavior.app (Algebra.denote .intersection) Behavior.maybeCast))
  apply Behavior.ext; intro a; apply Behavior.ext; intro x
  symm
  change Behavior.app (TestingLogic.Testable.maybeMap a) x = _
  rw [TestingLogic.Testable.maybeMap_apply]
  simp only [Behavior.comp_apply, Behavior.tran_apply, Behavior.identity_apply]
  rfl

private theorem nattest_eq : Z2NATTEST = Basis.concrete.natTest := by
  rw [z2nattest_def]
  simp only [app_embed, comp_embed]
  apply congrArg embed
  change _ = TestingLogic.Testable.natTest
  rw [TestingLogic.Testable.natTest, Behavior.leastFixedPoint_apply]
  apply congrArg Behavior.fixed
  apply Behavior.ext; intro r; apply Behavior.ext; intro x
  symm
  rw [TestingLogic.Testable.natTestStep_apply]
  simp only [Behavior.comp_apply, Behavior.b_eval, Behavior.tran_apply, Behavior.identity_apply]

private theorem natguard_eq : Z2NATGUARD = Basis.concrete.natGuard := by
  change Z2NATGUARD = embed Completion.natGuard
  rw [z2natguard_def, nattest_eq, num_eq]
  change comp (app S (comp (embed TestingLogic.Testable.natTest)
      (embed TestingLogic.Testable.natType)))
    (app CB (embed TestingLogic.Testable.natType)) = embed Completion.natGuard
  apply ext_app; intro f; apply ext_app; intro x
  rw [Completion.comp_apply, Completion.subs_apply, cb_apply, Completion.comp_apply]
  approximate_completion
  symm
  unfold Completion.natGuard SystemF.Certificate.test
  beta
  simp only [Fin.cases_zero]
  exact congrArg (fun u => Behavior.app u _) (Behavior.comp_apply _ _ _)

private theorem hd_eq : Z2HD = Basis.concrete.hd := by
  rw [z2hd_def]
  apply ext_app; intro x
  simp only [Basis.hd, Basis.concrete, Completion.tran_apply, Completion.identity_apply]
  approximate_completion
  exact Behavior.box_apply _ _

private theorem tl_eq : Z2TL = Basis.concrete.tl := by
  rw [z2tl_def]
  apply ext_app; intro x
  simp only [Basis.tl, Basis.concrete, Completion.tran_apply, Completion.identity_apply]
  approximate_completion
  change Behavior.app (Behavior.box Behavior.falseSelector) _ = _
  rw [Behavior.box_apply]
  rfl

private theorem fls_eq : Z2FLS = Basis.concrete.fls := z2fls_def

private theorem neg_eq (a : Completion) : app Z2NEG a = Basis.concrete.neg a := by
  rw [z2_neg_apply, fls_eq]; rfl

private theorem all_eq (a : Completion) : app Z2ALL a = Basis.concrete.all a := by
  rw [z2_all_apply, unc_eq]; rfl

private theorem conj_eq (a b : Completion) :
    app (app Z2CONJ a) b = Basis.concrete.conj a b := by
  rw [z2_conj_apply, neg_eq, neg_eq]; rfl

private theorem eq_eq : Z2EQ = Basis.concrete.eq Basis.concrete.hd Basis.concrete.tl := by
  rw [z2eq_def, conj_eq, hd_eq, tl_eq]; rfl

private theorem eq_comp_push (a c : Completion) :
    comp Z2EQ SUBS(comp PAIR a, c) = Basis.concrete.eq a c := by
  rw [eq_eq]
  change Basis.concrete.dot (Basis.concrete.eq Basis.concrete.hd Basis.concrete.tl)
    (Basis.concrete.push a c) = Basis.concrete.eq a c
  rw [Basis.eq_dot, Basis.hd_push, Basis.tl_push]

private theorem eq_comp (w : Completion) :
    comp Z2EQ w = Basis.concrete.eq (comp Basis.concrete.hd w) (comp Basis.concrete.tl w) := by
  rw [eq_eq]; exact Basis.eq_dot Basis.concrete _ _ _

private theorem isnum_comp (a : Completion) :
    comp Z2ISNUM a = Basis.concrete.isNum a := by
  have hi : Z2ISNUM = Basis.concrete.isNum Basis.concrete.i := by
    rw [z2isnum_def, conj_eq, eq_comp_push, num_eq, nattest_eq]
    have hr (x : Completion) : comp x I = x := Basis.concrete.right x
    change Basis.concrete.conj (Basis.concrete.atom Basis.concrete.natCast I)
      (Basis.concrete.eq Basis.concrete.natTest (app K I)) =
      Basis.concrete.conj (Basis.concrete.atom (comp Basis.concrete.natCast I) I)
        (Basis.concrete.eq (comp Basis.concrete.natTest I) (app K I))
    rw [hr, hr]
  rw [hi]
  change Basis.concrete.dot (Basis.concrete.isNum Basis.concrete.i) a = _
  rw [Basis.isNum_dot, Basis.concrete.left]

private theorem alln_eq (a : Completion) : app Z2ALLN a = Basis.concrete.allN a := by
  rw [z2_alln_apply, all_eq, isnum_comp, hd_eq]; rfl

private theorem exists_eq (a : Completion) : app Z2EXISTS a = Basis.concrete.existsS a := by
  rw [z2_exists_apply, neg_eq, all_eq, neg_eq]; rfl

/-- Correspondence: any predicate closed under the `z2.theory` rules satisfies
`Shallow.Basis.concrete.Closed`. -/
theorem SourceClosed.toClosed {V : Completion → Prop} (h : SourceClosed V) :
    Basis.concrete.Closed V where
  domain_form := trivial
  order_in := h.order_in
  order_out := h.order_out
  nat_in := fun p q hle => by
    rw [← natguard_eq] at hle
    have hv := h.nat_in p q hle
    rwa [alln_eq, hd_eq] at hv
  nat_out := fun p q hv => by
    rw [← natguard_eq]
    apply h.nat_out
    rwa [alln_eq, hd_eq]
  form_atom := h.form_atom
  form_imp := h.form_imp
  form_all := fun a ha => by
    have hv := h.form_all a ha
    rwa [all_eq] at hv
  sub := h.sub
  mp := h.mp
  k_ax := h.k_ax
  s_ax := fun a w ha h1 h2 => by
    rw [← hd_eq] at h1
    rw [← tl_eq] at h2
    have hv := h.s_ax a w ha h1 h2
    rwa [hd_eq, tl_eq] at hv
  dne := fun a ha => by
    have hv := h.dne a ha
    rwa [neg_eq, neg_eq] at hv
  gen := fun a ha => by
    have hv := h.gen a ha
    rwa [all_eq] at hv
  inst := fun a t ha => by
    have hv := h.inst a t ha
    rwa [all_eq] at hv
  vac := fun a ha => by
    have hv := h.vac a ha
    rwa [all_eq, tl_eq] at hv
  dist_all := fun a b ha hb => by
    have hv := h.dist_all a b ha hb
    rwa [all_eq, all_eq, all_eq] at hv
  leibniz := fun a w ha => by
    have hv := h.leibniz a w ha
    rwa [eq_comp, hd_eq, tl_eq] at hv
  comprehension := fun a ha => by
    have hv := h.comprehension a ha
    rwa [exists_eq, alln_eq, conj_eq, hd_eq, tl_eq] at hv
  set_induct := by
    have hv := h.set_induct
    rwa [all_eq, alln_eq, alln_eq, hd_eq, tl_eq] at hv
  num_zero := by
    have hv := h.num_zero
    rwa [isnum_comp] at hv
  num_succ := by
    have hv := h.num_succ
    rwa [alln_eq, isnum_comp, hd_eq] at hv
  num_add := by
    have hv := h.num_add
    rwa [alln_eq, alln_eq, isnum_comp, add_eq, hd_eq, tl_eq] at hv
  num_mul := by
    have hv := h.num_mul
    rwa [alln_eq, alln_eq, isnum_comp, mul_eq, hd_eq, tl_eq] at hv
  disjoint := by
    have hv := h.disjoint
    rwa [alln_eq, neg_eq, eq_comp_push, hd_eq] at hv
  injective := by
    have hv := h.injective
    rwa [alln_eq, alln_eq, eq_comp_push, eq_comp_push, hd_eq, tl_eq] at hv
  add_zero := by
    have hv := h.add_zero
    rwa [alln_eq, eq_comp_push, add_eq, hd_eq] at hv
  add_succ := by
    have hv := h.add_succ
    rwa [alln_eq, alln_eq, eq_comp_push, add_eq, hd_eq, tl_eq] at hv
  mul_zero := by
    have hv := h.mul_zero
    rwa [alln_eq, eq_comp_push, mul_eq, hd_eq] at hv
  mul_succ := by
    have hv := h.mul_succ
    rwa [alln_eq, alln_eq, eq_comp_push, add_eq, mul_eq, hd_eq, tl_eq] at hv

/-- Full second-order arithmetic (`Hstar.Power.Deriv .full`) compiles directly
into any predicate closed under the `z2.theory` rules. -/
theorem SourceClosed.power_translation {V : Completion → Prop} (h : SourceClosed V)
    {q : Hstar.Power.Pred []} (d : Hstar.Power.Deriv .full q) :
    V (Shallow.transPred Basis.concrete q) :=
  Hstar.Power.shallow_translation h.toClosed d

end Hstar.Pomagma.Z2Correspondence
