module

public import Hstar.Hereditary.FunctorialClosure
public import Hstar.Boox
public import Hstar.BasicTypes
import Hstar.TypeConstructionExamples
import Hstar.Pomagma.Binder
import Hstar.Pomagma.Combinators
import Hstar.A.Join
import Hstar.CastComposition
public import Hstar.AlgebraicCasts
public import Hstar.Hereditary.CodeCombinators
import Hstar.Hereditary.CodeGenericApplication

/-!
# Code casts in the combinator form of Pomagma's Horn rules

Write `CAST c = A (codeGen c)` for a code term `c` built from `VAR = I`,
`ANY = K <I, I>` and `ARR` (`Hstar.Hereditary.CodeCombinators`). This
module supplies the statements that generic Horn rules about `CAST` need:

* the named raw types are code casts: `CAST VAR = DIV`, `CAST ANY = I`, and
  SEMI, BOOOL, BOOX, MAAYBE, SUUM, PROOD at their codes (`codeCast_var`,
  `codeCast_any`, `codeCast_semi`, ...);
* the standard combinators are fixed by the casts of their simple types at
  every choice of code terms (`IsCodeTerm.fixes_k`, `IsCodeTerm.fixes_s`,
  ...). With the application rule `IsCodeTerm.app_fixed` these give the
  inhabitant facts of `types.theory`, e.g. `BOOX (CI x) = CI x`;
* every code cast commutes with A (`IsCodeTerm.codeCast_aBind`);
* A at a cast generator, or at a code term, is a closure literal that may
  stand at the result of a cast generator (`CastGen.const_aConstructor`,
  `IsCodeTerm.castGen_const`), and every code generator is a cast
  generator (`IsCodeTerm.castGen`).
-/

@[expose] public section

namespace Hstar.Hereditary

open Observation (Behavior)
open Observation.Behavior
open CodeCombinator

/-- `CAST c = A (codeGen c)`, the cast of a code term. -/
abbrev codeCast (c : Behavior) : Behavior := app aConstructor (app codeGen c)

/-- `ARR a b`, the code term of an arrow. -/
abbrev codeArr (a b : Behavior) : Behavior := app (app arr a) b

theorem codeCast_codeTerm (t : Code 1) : codeCast (codeTerm t) = codeRaw t :=
  aConstructor_codeGen t

/-! ## The named raw types are code casts -/

theorem codeGen_var_apply (r s : Behavior) : app (app (app codeGen var) r) s = r := by
  rw [codeGen_apply, var, Behavior.identity_apply, pair_fst]

theorem codeGen_any_apply (r s : Behavior) :
    app (app (app codeGen any) r) s = Algebra.denote .identity := by
  rw [codeGen_apply, any, k_apply, pair_fst]

/-- `CAST VAR = DIV`. -/
theorem codeCast_var : codeCast var = div := by
  have h : app codeGen var = Algebra.denote .k := by
    apply ext
    intro r
    apply ext
    intro s
    rw [codeGen_var_apply, k_apply]
  rw [codeCast, h, aConstructor_k]

/-- `CAST ANY = I`. -/
theorem codeCast_any : codeCast any = Algebra.denote .identity := by
  have h : app codeGen any =
      app (Algebra.denote .k) (app (Algebra.denote .k) (Algebra.denote .identity)) := by
    apply ext
    intro r
    apply ext
    intro s
    rw [codeGen_any_apply, k_apply, k_apply]
  rw [codeCast, h, aBind_section, k_apply]

private theorem codeCast_polyCode {m : Nat} (arity : Fin m → Nat) :
    codeCast (codeTerm (polyCode m arity)) = Polynomial.raw arity :=
  (codeCast_codeTerm _).trans (codeRaw_polyCode m arity)

/-- `SEMI = CAST (ARR VAR VAR)`. -/
theorem codeCast_semi : codeCast (codeArr var var) = rawSemi :=
  (codeCast_polyCode (fun _ : Fin 1 => 0)).trans TypeConstruction.Examples.polynomial_semi

/-- `BOOOL = CAST (ARR VAR (ARR VAR VAR))`. -/
theorem codeCast_boool : codeCast (codeArr var (codeArr var var)) = rawBoool :=
  (codeCast_polyCode (fun _ : Fin 2 => 0)).trans booolCast.raw_eq.symm

/-- `BOOX = CAST (ARR (ARR ANY VAR) VAR)`. -/
theorem codeCast_boox : codeCast (codeArr (codeArr any var) var) = rawBoox :=
  codeCast_polyCode booxArity

/-- `MAAYBE = CAST (ARR VAR (ARR (ARR ANY VAR) VAR))`. -/
theorem codeCast_maaybe :
    codeCast (codeArr var (codeArr (codeArr any var) var)) = rawMaaybe :=
  (codeCast_polyCode maaybeArity).trans maaybeCast.raw_eq.symm

/-- `SUUM = CAST (ARR (ARR ANY VAR) (ARR (ARR ANY VAR) VAR))`. -/
theorem codeCast_suum :
    codeCast (codeArr (codeArr any var) (codeArr (codeArr any var) var)) = rawSuum :=
  (codeCast_polyCode suumArity).trans suumCast.raw_eq.symm

/-- `PROOD = CAST (ARR (ARR ANY (ARR ANY VAR)) VAR)`. -/
theorem codeCast_prood :
    codeCast (codeArr (codeArr any (codeArr any var)) var) = rawProod :=
  (codeCast_polyCode proodArity).trans proodCast.raw_eq.symm

/-! ## Typed combinators -/

/-- A finite closed code-typed term is fixed by the cast of its code term. -/
theorem codeCast_fixes_of_typed {t : LambdaKappa 0} {c : Code 1}
    (ht : CodeTyped Fin.elim0 t c) {v : Behavior} (hv : t.denote Fin.elim0 = v) :
    app (codeCast (codeTerm c)) v = v := by
  rw [codeCast_codeTerm, ← hv]
  exact codeRaw_fixes_typed ht

/-- `I : a -> a`. -/
theorem IsCodeTerm.fixes_identity {a : Behavior} (ha : IsCodeTerm a) :
    app (codeCast (codeArr a a)) (Algebra.denote .identity) = Algebra.denote .identity := by
  obtain ⟨ta, rfl⟩ := ha.exists_code
  exact codeCast_fixes_of_typed (c := .arrow ta ta) (.lam (.var _ 0))
    LambdaKappa.identity_denote

/-- `K : a -> b -> a`. -/
theorem IsCodeTerm.fixes_k {a b : Behavior} (ha : IsCodeTerm a) (hb : IsCodeTerm b) :
    app (codeCast (codeArr a (codeArr b a))) (Algebra.denote .k) = Algebra.denote .k := by
  obtain ⟨ta, rfl⟩ := ha.exists_code
  obtain ⟨tb, rfl⟩ := hb.exists_code
  refine codeCast_fixes_of_typed (c := .arrow ta (.arrow tb ta)) (t := .lam (.lam (.var 1)))
    (.lam (.lam (.var _ 1))) ?_
  apply ext; intro x; apply ext; intro y
  rw [LambdaKappa.denote_lam_apply, LambdaKappa.denote_lam_apply, k_apply]
  rfl

/-- `F : a -> b -> b`. -/
theorem IsCodeTerm.fixes_false {a b : Behavior} (ha : IsCodeTerm a) (hb : IsCodeTerm b) :
    app (codeCast (codeArr a (codeArr b b))) falseSelector = falseSelector := by
  obtain ⟨ta, rfl⟩ := ha.exists_code
  obtain ⟨tb, rfl⟩ := hb.exists_code
  refine codeCast_fixes_of_typed (c := .arrow ta (.arrow tb tb)) (t := .lam (.lam (.var 0)))
    (.lam (.lam (.var _ 0))) ?_
  apply ext; intro x; apply ext; intro y
  rw [LambdaKappa.denote_lam_apply, LambdaKappa.denote_lam_apply, falseSelector_apply]
  rfl

/-- `J : a -> a -> a`. -/
theorem IsCodeTerm.fixes_j {a : Behavior} (ha : IsCodeTerm a) :
    app (codeCast (codeArr a (codeArr a a))) (Algebra.denote .j) = Algebra.denote .j := by
  obtain ⟨ta, rfl⟩ := ha.exists_code
  refine codeCast_fixes_of_typed (c := .arrow ta (.arrow ta ta))
    (t := .lam (.lam (.join (.var 1) (.var 0))))
    (.lam (.lam (.join (.var _ 1) (.var _ 0)))) ?_
  apply ext; intro x; apply ext; intro y
  rw [LambdaKappa.denote_lam_apply, LambdaKappa.denote_lam_apply, LambdaKappa.denote_join,
    j_apply]
  rfl

/-- `CI : a -> (a -> b) -> b`. -/
theorem IsCodeTerm.fixes_box {a b : Behavior} (ha : IsCodeTerm a) (hb : IsCodeTerm b) :
    app (codeCast (codeArr a (codeArr (codeArr a b) b))) (Algebra.denote .box) =
      Algebra.denote .box := by
  obtain ⟨ta, rfl⟩ := ha.exists_code
  obtain ⟨tb, rfl⟩ := hb.exists_code
  refine codeCast_fixes_of_typed (c := .arrow ta (.arrow (.arrow ta tb) tb))
    (t := .lam (.lam (.app (.var 0) (.var 1))))
    (.lam (.lam (.app (.var _ 0) (.var _ 1)))) ?_
  apply ext; intro x; apply ext; intro f
  rw [LambdaKappa.denote_lam_apply, LambdaKappa.denote_lam_apply]
  exact (box_apply x f).symm

/-- `B : (b -> c) -> (a -> b) -> a -> c`. -/
theorem IsCodeTerm.fixes_b {a b c : Behavior} (ha : IsCodeTerm a) (hb : IsCodeTerm b)
    (hc : IsCodeTerm c) :
    app (codeCast (codeArr (codeArr b c) (codeArr (codeArr a b) (codeArr a c))))
      (Algebra.denote .b) = Algebra.denote .b := by
  obtain ⟨ta, rfl⟩ := ha.exists_code
  obtain ⟨tb, rfl⟩ := hb.exists_code
  obtain ⟨tc, rfl⟩ := hc.exists_code
  refine codeCast_fixes_of_typed (c := .arrow (.arrow tb tc) (.arrow (.arrow ta tb) (.arrow ta tc)))
    (t := .lam (.lam (.lam (.app (.var 2) (.app (.var 1) (.var 0))))))
    (.lam (.lam (.lam (.app (.var _ 2) (.app (.var _ 1) (.var _ 0)))))) ?_
  apply ext; intro f; apply ext; intro g; apply ext; intro x
  rw [LambdaKappa.denote_lam_apply, LambdaKappa.denote_lam_apply, LambdaKappa.denote_lam_apply,
    b_eval]
  rfl

/-- `C : (a -> b -> c) -> b -> a -> c`. -/
theorem IsCodeTerm.fixes_c {a b c : Behavior} (ha : IsCodeTerm a) (hb : IsCodeTerm b)
    (hc : IsCodeTerm c) :
    app (codeCast (codeArr (codeArr a (codeArr b c)) (codeArr b (codeArr a c))))
      (Algebra.denote .c) = Algebra.denote .c := by
  obtain ⟨ta, rfl⟩ := ha.exists_code
  obtain ⟨tb, rfl⟩ := hb.exists_code
  obtain ⟨tc, rfl⟩ := hc.exists_code
  refine codeCast_fixes_of_typed (c := .arrow (.arrow ta (.arrow tb tc)) (.arrow tb (.arrow ta tc)))
    (t := .lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.var 1)))))
    (.lam (.lam (.lam (.app (.app (.var _ 2) (.var _ 0)) (.var _ 1))))) ?_
  apply ext; intro f; apply ext; intro y; apply ext; intro x
  rw [LambdaKappa.denote_lam_apply, LambdaKappa.denote_lam_apply, LambdaKappa.denote_lam_apply,
    tran_apply]
  rfl

/-- `S : (a -> b -> c) -> (a -> b) -> a -> c`. -/
theorem IsCodeTerm.fixes_s {a b c : Behavior} (ha : IsCodeTerm a) (hb : IsCodeTerm b)
    (hc : IsCodeTerm c) :
    app (codeCast (codeArr (codeArr a (codeArr b c)) (codeArr (codeArr a b) (codeArr a c))))
      (Algebra.denote .s) = Algebra.denote .s := by
  obtain ⟨ta, rfl⟩ := ha.exists_code
  obtain ⟨tb, rfl⟩ := hb.exists_code
  obtain ⟨tc, rfl⟩ := hc.exists_code
  refine codeCast_fixes_of_typed
    (c := .arrow (.arrow ta (.arrow tb tc)) (.arrow (.arrow ta tb) (.arrow ta tc)))
    (t := .lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0))))))
    (.lam (.lam (.lam (.app (.app (.var _ 2) (.var _ 0)) (.app (.var _ 1) (.var _ 0)))))) ?_
  apply ext; intro f; apply ext; intro g; apply ext; intro x
  rw [LambdaKappa.denote_lam_apply, LambdaKappa.denote_lam_apply, LambdaKappa.denote_lam_apply,
    subs_apply]
  rfl

/-- `W : (a -> a -> b) -> a -> b`. -/
theorem IsCodeTerm.fixes_w {a b : Behavior} (ha : IsCodeTerm a) (hb : IsCodeTerm b) :
    app (codeCast (codeArr (codeArr a (codeArr a b)) (codeArr a b))) (Algebra.denote .w) =
      Algebra.denote .w := by
  obtain ⟨ta, rfl⟩ := ha.exists_code
  obtain ⟨tb, rfl⟩ := hb.exists_code
  refine codeCast_fixes_of_typed (c := .arrow (.arrow ta (.arrow ta tb)) (.arrow ta tb))
    (t := .lam (.lam (.app (.app (.var 1) (.var 0)) (.var 0))))
    (.lam (.lam (.app (.app (.var _ 1) (.var _ 0)) (.var _ 0)))) ?_
  apply ext; intro f; apply ext; intro x
  rw [LambdaKappa.denote_lam_apply, LambdaKappa.denote_lam_apply, copy_apply]
  rfl

/-- `PAIR : a -> b -> (a -> b -> c) -> c`. -/
theorem IsCodeTerm.fixes_pair {a b c : Behavior} (ha : IsCodeTerm a) (hb : IsCodeTerm b)
    (hc : IsCodeTerm c) :
    app (codeCast (codeArr a (codeArr b (codeArr (codeArr a (codeArr b c)) c))))
      (Algebra.denote .pair) = Algebra.denote .pair := by
  obtain ⟨ta, rfl⟩ := ha.exists_code
  obtain ⟨tb, rfl⟩ := hb.exists_code
  obtain ⟨tc, rfl⟩ := hc.exists_code
  refine codeCast_fixes_of_typed
    (c := .arrow ta (.arrow tb (.arrow (.arrow ta (.arrow tb tc)) tc)))
    (t := .lam (.lam (.lam (.app (.app (.var 0) (.var 2)) (.var 1)))))
    (.lam (.lam (.lam (.app (.app (.var _ 0) (.var _ 2)) (.var _ 1))))) ?_
  apply ext; intro x; apply ext; intro y; apply ext; intro f
  rw [LambdaKappa.denote_lam_apply, LambdaKappa.denote_lam_apply, LambdaKappa.denote_lam_apply,
    pair_app]
  rfl

/-- `INL : a -> (a -> c) -> (b -> c) -> c`. -/
theorem IsCodeTerm.fixes_inl {a b c : Behavior} (ha : IsCodeTerm a) (hb : IsCodeTerm b)
    (hc : IsCodeTerm c) :
    app (codeCast (codeArr a (codeArr (codeArr a c) (codeArr (codeArr b c) c))))
      (Algebra.denote .inl) = Algebra.denote .inl := by
  obtain ⟨ta, rfl⟩ := ha.exists_code
  obtain ⟨tb, rfl⟩ := hb.exists_code
  obtain ⟨tc, rfl⟩ := hc.exists_code
  refine codeCast_fixes_of_typed
    (c := .arrow ta (.arrow (.arrow ta tc) (.arrow (.arrow tb tc) tc)))
    (t := .lam (.lam (.lam (.app (.var 1) (.var 2)))))
    (.lam (.lam (.lam (.app (.var _ 1) (.var _ 2))))) ?_
  apply ext; intro x; apply ext; intro f; apply ext; intro g
  rw [LambdaKappa.denote_lam_apply, LambdaKappa.denote_lam_apply, LambdaKappa.denote_lam_apply]
  exact (inl_apply x f g).symm

/-- `INR : b -> (a -> c) -> (b -> c) -> c`. -/
theorem IsCodeTerm.fixes_inr {a b c : Behavior} (ha : IsCodeTerm a) (hb : IsCodeTerm b)
    (hc : IsCodeTerm c) :
    app (codeCast (codeArr b (codeArr (codeArr a c) (codeArr (codeArr b c) c))))
      (Algebra.denote .inr) = Algebra.denote .inr := by
  obtain ⟨ta, rfl⟩ := ha.exists_code
  obtain ⟨tb, rfl⟩ := hb.exists_code
  obtain ⟨tc, rfl⟩ := hc.exists_code
  refine codeCast_fixes_of_typed
    (c := .arrow tb (.arrow (.arrow ta tc) (.arrow (.arrow tb tc) tc)))
    (t := .lam (.lam (.lam (.app (.var 0) (.var 2)))))
    (.lam (.lam (.lam (.app (.var _ 0) (.var _ 2))))) ?_
  apply ext; intro x; apply ext; intro f; apply ext; intro g
  rw [LambdaKappa.denote_lam_apply, LambdaKappa.denote_lam_apply, LambdaKappa.denote_lam_apply]
  exact (inr_apply x f g).symm

/-- TOP is fixed by every code cast. -/
theorem IsCodeTerm.fixes_top {c : Behavior} (hc : IsCodeTerm c) : app (codeCast c) ⊤ = ⊤ :=
  le_antisymm le_top (hc.isClosure.extensive ⊤)

/-! ## Commutation with A, DIV absorption, and closure literals -/

/-- Every code cast commutes with A: `CAST c (A f) = ABIND r s. CAST c (f r s)`. -/
theorem IsCodeTerm.codeCast_aBind {c : Behavior} (hc : IsCodeTerm c) (f : Behavior) :
    app (codeCast c) (app aConstructor f) =
      app aConstructor (Algebra.comp (app (Algebra.denote .b) (codeCast c)) f) :=
  aBind_preservesJoin_comm f _ _ hc.preservesJoin (doublePost_apply _ f)

/-- `FIXES V t` and `t BOT = BOT` give `DIV o t = DIV`. -/
theorem div_comp_of_universe_fixed {t : Behavior} (ht : app (Algebra.denote .closure) t = t)
    (hs : app t ⊥ = ⊥) : Algebra.comp div t = div :=
  TypeConstruction.IsClosure.div_comp ht hs

/-- `DIV o CAST c = DIV`. -/
theorem IsCodeTerm.div_comp {c : Behavior} (hc : IsCodeTerm c) :
    Algebra.comp div (codeCast c) = div :=
  TypeConstruction.IsClosure.div_comp hc.isClosure hc.bot

/-- The generator of every code term is a cast generator. -/
theorem IsCodeTerm.castGen {c : Behavior} (hc : IsCodeTerm c) : CastGen (app codeGen c) := by
  obtain ⟨t, rfl⟩ := hc.exists_code
  exact (codeTerm_isCodeGen t).castGen

/-- A at a cast generator is a closure literal at the result of a cast
generator: `CAST g |- CAST (K (K (A g)))`. -/
theorem CastGen.const_aConstructor {g : Behavior} (h : CastGen g) :
    CastGen (app (Algebra.denote .k) (app (Algebra.denote .k) (app aConstructor g))) :=
  .const h.isClosure h.preservesJoin h.bot (fun r s => by rw [inst, k_apply, k_apply])

/-- A code cast is a closure literal at the result of a cast generator. -/
theorem IsCodeTerm.castGen_const {c : Behavior} (hc : IsCodeTerm c) :
    CastGen (app (Algebra.denote .k) (app (Algebra.denote .k) (codeCast c))) :=
  hc.castGen.const_aConstructor

/-- A closure is a constant functor on pairs at either variance:
`FIXES V c |- COV (K (K c))` and `FIXES V c |- CONTRA (K (K c))`. -/
theorem fun_const_of_universe_fixed (pol : Bool) {c : Behavior}
    (hc : app (Algebra.denote .closure) c = c) :
    Fun pol (app (Algebra.denote .k) (app (Algebra.denote .k) c)) :=
  .const pol hc (fun r s => by rw [inst, k_apply, k_apply])

/-! ## Consequences of the application rule -/

/-- Inhabitants follow from typed combinators and the application rule:
`BOOX (CI x) = CI x`, using `CI : any -> (any -> a) -> a` and `CAST ANY = I`. -/
theorem rawBoox_box_of_codes (x : Behavior) : app rawBoox (box x) = box x := by
  have hb : IsCodeTerm (codeArr (codeArr any var) var) := .arr (.arr .any .var) .var
  have h := IsCodeTerm.app_fixed (f := Algebra.denote .box) (x := x) .any hb
    (IsCodeTerm.fixes_box .any .var) (by rw [← codeCast, codeCast_any, Behavior.identity_apply])
  rwa [← codeCast, codeCast_boox] at h

/-- One direction of naturality is free: if `e` is fixed at `ARR c d`, then
`CAST d (e x) <= e (CAST c x)`. -/
theorem IsCodeTerm.codeCast_app_le {c d e : Behavior} (hc : IsCodeTerm c) (hd : IsCodeTerm d)
    (he : app (codeCast (codeArr c d)) e = e) (x : Behavior) :
    app (codeCast d) (app e x) ≤ app e (app (codeCast c) x) := by
  have hfix : app (codeCast d) (app e (app (codeCast c) x)) = app e (app (codeCast c) x) :=
    IsCodeTerm.app_fixed hc hd he (hc.isClosure.idempotent x)
  calc app (codeCast d) (app e x)
      ≤ app (codeCast d) (app e (app (codeCast c) x)) :=
        app_mono le_rfl (app_mono le_rfl (hc.isClosure.extensive x))
    _ = app e (app (codeCast c) x) := hfix

end Hstar.Hereditary
