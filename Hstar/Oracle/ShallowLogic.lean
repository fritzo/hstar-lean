module

public import Hstar.Oracle.OpenBasis
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.KernelPower

/-! # Shallow tag-free order-kernel calculus with one unary predicate

Interprets second-order logic and arithmetic directly on `Completion` using
only monotone SKJA combinators, seven composition equations, and one unary
predicate `Valid`:

- Atomic formulas are native order comparisons `atom p q = K ∘ [p, q]`
  (holding at environment `e` iff `p e ≤ q e`), giving an exact bidirectional
  bridge `Valid (atom p q) ↔ p ≤ q` and `Valid (allN (atom (p ∘ hd) (q ∘ hd))) ↔ G p ≤ G q`.
- Implications are Church pairs `imp φ ψ = [φ, ψ]`.
- Universal quantifiers over all completed values are `all φ = K ∘ (K ∘ U φ)`.
- Well-formedness `Form φ` is just `Valid (imp φ φ)` (no second predicate).
- Numbers are native Scott numerals (`ZeroCut.number`), and sets are native
  `Completion` elements (`Kernel.extent` / `Kernel.reprSet`), with zero tags,
  zero syntax well-formedness guards, and a single 1-variable impredicative
  comprehension rule.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Shallow

/-- Seven combinatory composition equations plus the order relation and native
SKJA constants for Scott arithmetic. No syntax tags or antitone operations. -/
structure Basis (U : Type) (domain : Option U := none) where
  ap : U → U → U
  dot : U → U → U
  sub : U → U → U
  le : U → U → Prop
  i : U
  k : U
  ci : U
  pr : U
  unc : U
  bot : U
  top : U
  zero : U
  inr : U
  add : U
  mul : U
  natCast : U
  natTest : U
  natGuard : U
  le_refl : ∀ x, le x x
  left : ∀ x, dot i x = x
  right : ∀ x, dot x i = x
  assoc : ∀ x y z, dot (dot x y) z = dot x (dot y z)
  distribute : ∀ x y z, dot (sub x y) z = sub (dot x z) (dot y z)
  constant : ∀ x y, dot (ap k x) y = ap k x
  fst : ∀ x y, dot (ap ci k) (sub (dot pr x) y) = x
  snd : ∀ x y, dot (ap ci (ap k i)) (sub (dot pr x) y) = y
  under : ∀ x y, dot (ap unc x) y =
    ap unc (dot x (sub (dot pr (ap ci k)) (dot y (ap ci (ap k i)))))

namespace Basis
variable {U : Type} {domain : Option U} (b : Basis U domain)

/-! ## Tag-free combinatory syntax of environments, terms, and formulas -/

def hd : U := b.ap b.ci b.k
def tl : U := b.ap b.ci (b.ap b.k b.i)
def push (x y : U) : U := b.sub (b.dot b.pr x) y
def lift (s : U) : U := b.push b.hd (b.dot s b.tl)
def plug (t : U) : U := b.push t b.i

/-- Native Scott arithmetic combinators lifted pointwise over environments. -/
def bin (f x y : U) : U := b.sub (b.dot f x) y
def zeroT : U := b.ap b.k b.zero
def succT (x : U) : U := b.dot b.inr x
def addT (x y : U) : U := b.bin b.add x y
def mulT (x y : U) : U := b.bin b.mul x y

/-- Three mutually disjoint, tag-free formula constructors. -/
def atom (p q : U) : U := b.dot b.k (b.push p q)
def imp (φ ψ : U) : U := b.push φ ψ
def all (φ : U) : U := b.dot b.k (b.dot b.k (b.ap b.unc φ))

/-- Derived logical and arithmetic connectives (pure abbreviations). -/
def fls : U := b.atom (b.ap b.k b.top) (b.ap b.k b.bot)
def neg (φ : U) : U := b.imp φ b.fls
def conj (φ ψ : U) : U := b.neg (b.imp φ (b.neg ψ))
def iff (φ ψ : U) : U := b.conj (b.imp φ ψ) (b.imp ψ φ)
def eq (a x : U) : U := b.conj (b.atom a x) (b.atom x a)
def mem (a x : U) : U := b.atom (b.sub x a) (b.ap b.k b.bot)
/-- By default use the native cast and test. A supplied formula instead
recognizes inputs by ordinary composition. -/
def isNum (a : U) : U :=
  domain.elim (b.conj (b.atom (b.dot b.natCast a) a) (b.eq (b.dot b.natTest a) (b.ap b.k b.i)))
    (fun d => b.dot d a)
def allN (φ : U) : U := b.all (b.imp (b.isNum b.hd) φ)
def existsS (φ : U) : U := b.neg (b.all (b.neg φ))

/-! ## Substitution equations derived solely from the 7 basis laws -/

theorem hd_push (x y : U) : b.dot b.hd (b.push x y) = x := b.fst x y
theorem tl_push (x y : U) : b.dot b.tl (b.push x y) = y := b.snd x y

theorem push_dot (x y s : U) : b.dot (b.push x y) s = b.push (b.dot x s) (b.dot y s) := by
  simp only [push, b.distribute, b.assoc]

theorem bin_dot (f x y s : U) : b.dot (b.bin f x y) s = b.bin f (b.dot x s) (b.dot y s) := by
  simp only [bin, b.distribute, b.assoc]

theorem zeroT_dot (s : U) : b.dot b.zeroT s = b.zeroT := b.constant _ _
theorem succT_dot (x s : U) : b.dot (b.succT x) s = b.succT (b.dot x s) := b.assoc _ _ _
theorem addT_dot (x y s : U) : b.dot (b.addT x y) s = b.addT (b.dot x s) (b.dot y s) :=
  b.bin_dot _ _ _ _
theorem mulT_dot (x y s : U) : b.dot (b.mulT x y) s = b.mulT (b.dot x s) (b.dot y s) :=
  b.bin_dot _ _ _ _

theorem atom_dot (p q s : U) : b.dot (b.atom p q) s = b.atom (b.dot p s) (b.dot q s) := by
  simp only [atom, b.assoc, push_dot]

theorem imp_dot (φ ψ s : U) : b.dot (b.imp φ ψ) s = b.imp (b.dot φ s) (b.dot ψ s) :=
  b.push_dot φ ψ s

theorem all_dot (φ s : U) : b.dot (b.all φ) s = b.all (b.dot φ (b.lift s)) := by
  simp only [all, lift, push, hd, tl, b.assoc, b.under]

theorem fls_dot (s : U) : b.dot b.fls s = b.fls := by
  simp only [fls, atom_dot, b.constant]

theorem neg_dot (φ s : U) : b.dot (b.neg φ) s = b.neg (b.dot φ s) := by
  simp only [neg, imp_dot, fls_dot]

theorem conj_dot (φ ψ s : U) : b.dot (b.conj φ ψ) s = b.conj (b.dot φ s) (b.dot ψ s) := by
  simp only [conj, neg_dot, imp_dot]

theorem iff_dot (φ ψ s : U) : b.dot (b.iff φ ψ) s = b.iff (b.dot φ s) (b.dot ψ s) := by
  simp only [iff, conj_dot, imp_dot]

theorem eq_dot (a x s : U) : b.dot (b.eq a x) s = b.eq (b.dot a s) (b.dot x s) := by
  simp only [eq, conj_dot, atom_dot]

theorem mem_dot (a x s : U) : b.dot (b.mem a x) s = b.mem (b.dot a s) (b.dot x s) := by
  simp only [mem, atom_dot, b.distribute, b.constant]

theorem isNum_dot (a s : U) : b.dot (b.isNum a) s = b.isNum (b.dot a s) := by
  cases domain with
  | some d => exact b.assoc d a s
  | none => simp only [isNum, Option.elim, conj_dot, atom_dot, eq_dot, b.assoc, b.constant]

theorem allN_dot (φ s : U) : b.dot (b.allN φ) s = b.allN (b.dot φ (b.lift s)) := by
  simp only [allN, all_dot, imp_dot, isNum_dot, lift, hd_push]

theorem existsS_dot (φ s : U) : b.dot (b.existsS φ) s = b.existsS (b.dot φ (b.lift s)) := by
  simp only [existsS, neg_dot, all_dot]

theorem lift_dot (s t : U) : b.dot (b.lift s) (b.lift t) = b.lift (b.dot s t) := by
  simp only [lift, push_dot, hd_push, b.assoc, tl_push]

theorem lift_plug (t s : U) : b.dot (b.lift s) (b.plug t) = b.push t s := by
  simp only [lift, plug, push_dot, hd_push, b.assoc, tl_push, b.right]

theorem push_tl_lift (t : U) : b.dot (b.push b.hd (b.dot b.tl b.tl)) (b.lift (b.plug t)) =
    b.push b.hd b.tl := by
  simp only [lift, plug, push_dot, hd_push, b.assoc, tl_push, b.left]

/-- Well-formedness of a formula is just self-implication `Valid [φ, φ]`. -/
def Form (V : U → Prop) (φ : U) : Prop := V (b.imp φ φ)

/-! ## Closed second-order arithmetic axioms (0 free variables each) -/

def v0 : U := b.hd
def v1 : U := b.dot b.hd b.tl

def compAxiom (φ : U) : U :=
  b.existsS (b.allN (b.iff (b.mem b.v0 b.v1)
    (b.dot φ (b.push b.hd (b.dot b.tl b.tl)))))

def setInductAxiom : U :=
  b.all (b.imp (b.mem b.zeroT b.v0)
    (b.imp (b.allN (b.imp (b.mem b.v0 b.v1) (b.mem (b.succT b.v0) b.v1)))
      (b.allN (b.mem b.v0 b.v1))))

def numZeroAxiom : U := b.isNum b.zeroT
def numSuccAxiom : U := b.allN (b.isNum (b.succT b.v0))
def numAddAxiom : U := b.allN (b.allN (b.isNum (b.addT b.v1 b.v0)))
def numMulAxiom : U := b.allN (b.allN (b.isNum (b.mulT b.v1 b.v0)))
def disjointAxiom : U := b.allN (b.neg (b.eq (b.succT b.v0) b.zeroT))
def injectiveAxiom : U := b.allN (b.allN (b.imp (b.eq (b.succT b.v1) (b.succT b.v0)) (b.eq b.v1 b.v0)))
def addZAxiom : U := b.allN (b.eq (b.addT b.v0 b.zeroT) b.v0)
def addSAxiom : U := b.allN (b.allN (b.eq (b.addT b.v1 (b.succT b.v0)) (b.succT (b.addT b.v1 b.v0))))
def mulZAxiom : U := b.allN (b.eq (b.mulT b.v0 b.zeroT) b.zeroT)
def mulSAxiom : U := b.allN (b.allN (b.eq (b.mulT b.v1 (b.succT b.v0)) (b.addT (b.mulT b.v1 b.v0) b.v1)))

/-- The carrier-independent logical rules and comparison bridges. -/
structure Logic (V : U → Prop) : Prop where
  order_in : ∀ p q, b.le p q → V (b.atom p q)
  order_out : ∀ p q, V (b.atom p q) → b.le p q
  -- Formation and substitution (all ≤ 2 vars)
  form_atom : ∀ p q, b.Form V (b.atom p q)
  form_imp : ∀ φ ψ, b.Form V φ → b.Form V ψ → b.Form V (b.imp φ ψ)
  form_all : ∀ φ, b.Form V φ → b.Form V (b.all φ)
  sub : ∀ φ s, V φ → V (b.dot φ s)
  -- Classical propositional logic (all ≤ 2 vars)
  mp : ∀ φ ψ, V φ → V (b.imp φ ψ) → V ψ
  k_ax : ∀ φ ψ, b.Form V φ → b.Form V ψ → V (b.imp φ (b.imp ψ φ))
  s_ax : ∀ φ w, b.Form V φ → b.Form V (b.dot b.hd w) → b.Form V (b.dot b.tl w) →
    V (b.imp (b.imp φ (b.imp (b.dot b.hd w) (b.dot b.tl w)))
      (b.imp (b.imp φ (b.dot b.hd w)) (b.imp φ (b.dot b.tl w))))
  dne : ∀ φ, b.Form V φ → V (b.imp (b.neg (b.neg φ)) φ)
  -- Quantifiers and Leibniz equality (all ≤ 2 vars)
  gen : ∀ φ, V φ → V (b.all φ)
  inst : ∀ φ t, b.Form V φ → V (b.imp (b.all φ) (b.dot φ (b.plug t)))
  vac : ∀ φ, b.Form V φ → V (b.imp φ (b.all (b.dot φ b.tl)))
  dist_all : ∀ φ ψ, b.Form V φ → b.Form V ψ →
    V (b.imp (b.all (b.imp φ ψ)) (b.imp (b.all φ) (b.all ψ)))
  leibniz : ∀ φ w, b.Form V φ →
    V (b.imp (b.eq (b.dot b.hd w) (b.dot b.tl w))
      (b.imp (b.dot φ (b.plug (b.dot b.hd w))) (b.dot φ (b.plug (b.dot b.tl w)))))

/-- A custom carrier formula must decode on all inputs. The default
cast-and-test formula is well formed by the logical rules alone. -/
def DomainForm (V : U → Prop) : Prop :=
  match domain with
  | none => True
  | some d => b.Form V d

/-- The shallow Horn calculus: one unary predicate `V`, at most two free
variables per rule, bidirectional `LESS` and `natGuard` bridges, 1-variable
impredicative comprehension, and closed arithmetic facts. -/
structure Closed (V : U → Prop) : Prop extends b.Logic V where
  domain_form : b.DomainForm V
  -- Numeral-guard bridges (all ≤ 2 vars)
  nat_in : ∀ p q, b.le (b.ap b.natGuard p) (b.ap b.natGuard q) →
    V (b.allN (b.atom (b.dot p b.hd) (b.dot q b.hd)))
  nat_out : ∀ p q, V (b.allN (b.atom (b.dot p b.hd) (b.dot q b.hd))) →
    b.le (b.ap b.natGuard p) (b.ap b.natGuard q)
  -- 1-variable impredicative comprehension
  comprehension : ∀ φ, b.Form V φ → V (b.compAxiom φ)
  -- 0-variable closed arithmetic and set induction axioms
  set_induct : V b.setInductAxiom
  num_zero : V b.numZeroAxiom
  num_succ : V b.numSuccAxiom
  num_add : V b.numAddAxiom
  num_mul : V b.numMulAxiom
  disjoint : V b.disjointAxiom
  injective : V b.injectiveAxiom
  add_zero : V b.addZAxiom
  add_succ : V b.addSAxiom
  mul_zero : V b.mulZAxiom
  mul_succ : V b.mulSAxiom

/-! ## Derived helpers in any `Closed` predicate -/

section Derived
variable {U : Type} {domain : Option U} {b : Basis U domain} {V : U → Prop} (h : b.Closed V)
include h

theorem Closed.form_sub {φ : U} (hf : b.Form V φ) (s : U) : b.Form V (b.dot φ s) := by
  have e := h.sub (b.imp φ φ) s hf
  rwa [b.imp_dot] at e

theorem Closed.form_fls : b.Form V b.fls := h.form_atom _ _
theorem Closed.form_neg {φ : U} (hf : b.Form V φ) : b.Form V (b.neg φ) :=
  h.form_imp _ _ hf h.form_fls
theorem Closed.form_conj {φ ψ : U} (hφ : b.Form V φ) (hψ : b.Form V ψ) : b.Form V (b.conj φ ψ) :=
  h.form_neg (h.form_imp _ _ hφ (h.form_neg hψ))
theorem Closed.form_iff {φ ψ : U} (hφ : b.Form V φ) (hψ : b.Form V ψ) : b.Form V (b.iff φ ψ) :=
  h.form_conj (h.form_imp _ _ hφ hψ) (h.form_imp _ _ hψ hφ)
theorem Closed.form_eq (a x : U) : b.Form V (b.eq a x) :=
  h.form_conj (h.form_atom _ _) (h.form_atom _ _)
theorem Closed.form_mem (a x : U) : b.Form V (b.mem a x) := h.form_atom _ _
theorem Closed.form_isNum (a : U) : b.Form V (b.isNum a) := by
  cases domain with
  | none => exact h.form_conj (h.form_atom _ _) (h.form_eq _ _)
  | some d => exact h.form_sub (φ := d) h.domain_form a
theorem Closed.form_allN {φ : U} (hφ : b.Form V φ) : b.Form V (b.allN φ) :=
  h.form_all _ (h.form_imp _ _ (h.form_isNum _) hφ)
theorem Closed.form_existsS {φ : U} (hφ : b.Form V φ) : b.Form V (b.existsS φ) :=
  h.form_neg (h.form_all _ (h.form_neg hφ))

theorem Closed.s_rule {φ ψ χ : U} (hφ : b.Form V φ) (hψ : b.Form V ψ) (hχ : b.Form V χ) :
    V (b.imp (b.imp φ (b.imp ψ χ)) (b.imp (b.imp φ ψ) (b.imp φ χ))) := by
  have hs := h.s_ax φ (b.push ψ χ) hφ (by rwa [b.hd_push]) (by rwa [b.tl_push])
  rwa [b.hd_push, b.tl_push] at hs

theorem Closed.leibniz_rule {φ a x : U} (hφ : b.Form V φ) :
    V (b.imp (b.eq a x) (b.imp (b.dot φ (b.plug a)) (b.dot φ (b.plug x)))) := by
  have hl := h.leibniz φ (b.push a x) hφ
  rwa [b.hd_push, b.tl_push] at hl

theorem Closed.imp_trans {φ ψ χ : U} (hφ : b.Form V φ) (hψ : b.Form V ψ) (hχ : b.Form V χ)
    (d1 : V (b.imp φ ψ)) (d2 : V (b.imp ψ χ)) : V (b.imp φ χ) :=
  h.mp _ _ d1 (h.mp _ _ (h.mp _ _ d2 (h.k_ax _ _ (h.form_imp _ _ hψ hχ) hφ))
    (h.s_rule hφ hψ hχ))

theorem Closed.imp_comp {φ ψ χ : U} (hφ : b.Form V φ) (hψ : b.Form V ψ) (hχ : b.Form V χ) :
    V (b.imp (b.imp ψ χ) (b.imp (b.imp φ ψ) (b.imp φ χ))) :=
  h.imp_trans (h.form_imp _ _ hψ hχ) (h.form_imp _ _ hφ (h.form_imp _ _ hψ hχ))
    (h.form_imp _ _ (h.form_imp _ _ hφ hψ) (h.form_imp _ _ hφ hχ))
    (h.k_ax _ _ (h.form_imp _ _ hψ hχ) hφ) (h.s_rule hφ hψ hχ)

theorem Closed.imp_flip {φ ψ χ : U} (hφ : b.Form V φ) (hψ : b.Form V ψ) (hχ : b.Form V χ) :
    V (b.imp (b.imp φ (b.imp ψ χ)) (b.imp ψ (b.imp φ χ))) := by
  have hφψ := h.form_imp _ _ hφ hψ
  have hφχ := h.form_imp _ _ hφ hχ
  have hψχ := h.form_imp _ _ hψ hχ
  have hφψχ := h.form_imp _ _ hφ hψχ
  have hψφψ := h.form_imp _ _ hψ hφψ
  have hψφχ := h.form_imp _ _ hψ hφχ
  have hmid := h.form_imp _ _ hφψ hφχ
  have hs1 : V (b.imp (b.imp ψ (b.imp (b.imp φ ψ) (b.imp φ χ)))
      (b.imp (b.imp ψ (b.imp φ ψ)) (b.imp ψ (b.imp φ χ)))) :=
    h.s_rule hψ hφψ hφχ
  have hcomp : V (b.imp (b.imp φ (b.imp ψ χ)) (b.imp ψ (b.imp (b.imp φ ψ) (b.imp φ χ)))) :=
    h.imp_trans hφψχ hmid (h.form_imp _ _ hψ hmid)
      (h.s_rule hφ hψ hχ) (h.k_ax _ _ hmid hψ)
  have hstep1 : V (b.imp (b.imp φ (b.imp ψ χ))
      (b.imp (b.imp ψ (b.imp φ ψ)) (b.imp ψ (b.imp φ χ)))) :=
    h.imp_trans hφψχ (h.form_imp _ _ hψ hmid) (h.form_imp _ _ hψφψ hψφχ) hcomp hs1
  have hstep2 := h.s_rule hφψχ hψφψ hψφχ
  have hk : V (b.imp (b.imp φ (b.imp ψ χ)) (b.imp ψ (b.imp φ ψ))) :=
    h.mp _ _ (h.k_ax ψ φ hψ hφ) (h.k_ax _ _ hψφψ hφψχ)
  exact h.mp _ _ hk (h.mp _ _ hstep1 hstep2)

theorem Closed.ex_falso {φ : U} (hφ : b.Form V φ) : V (b.imp b.fls φ) :=
  h.imp_trans h.form_fls (h.form_neg (h.form_neg hφ)) hφ
    (h.k_ax b.fls (b.neg φ) h.form_fls (h.form_neg hφ)) (h.dne φ hφ)

theorem Closed.conj_intro {φ ψ : U} (hφ : b.Form V φ) (hψ : b.Form V ψ) :
    V (b.imp φ (b.imp ψ (b.conj φ ψ))) := by
  have hnψ := h.form_neg hψ
  have hφnψ := h.form_imp _ _ hφ hnψ
  have hmp1 : V (b.imp φ (b.imp (b.imp φ (b.neg ψ)) (b.neg ψ))) :=
    h.mp _ _ hφnψ (h.imp_flip hφnψ hφ hnψ)
  have hmp2 : V (b.imp ψ (b.imp (b.neg ψ) b.fls)) :=
    h.mp _ _ hnψ (h.imp_flip hnψ hψ h.form_fls)
  have hcomp : V (b.imp (b.imp (b.neg ψ) b.fls)
      (b.imp (b.imp (b.imp φ (b.neg ψ)) (b.neg ψ)) (b.imp (b.imp φ (b.neg ψ)) b.fls))) :=
    h.imp_comp hφnψ hnψ h.form_fls
  have h3 : V (b.imp ψ (b.imp (b.imp (b.imp φ (b.neg ψ)) (b.neg ψ)) (b.conj φ ψ))) :=
    h.imp_trans hψ (h.form_imp _ _ hnψ h.form_fls)
      (h.form_imp _ _ (h.form_imp _ _ hφnψ hnψ) (h.form_conj hφ hψ)) hmp2 hcomp
  have h4 : V (b.imp (b.imp (b.imp φ (b.neg ψ)) (b.neg ψ)) (b.imp ψ (b.conj φ ψ))) :=
    h.mp _ _ h3 (h.imp_flip hψ (h.form_imp _ _ hφnψ hnψ) (h.form_conj hφ hψ))
  exact h.imp_trans hφ (h.form_imp _ _ hφnψ hnψ)
    (h.form_imp _ _ hψ (h.form_conj hφ hψ)) hmp1 h4

theorem Closed.conj_left {φ ψ : U} (hφ : b.Form V φ) (hψ : b.Form V ψ) :
    V (b.imp (b.conj φ ψ) φ) := by
  have h1 : V (b.imp (b.neg φ) (b.imp φ (b.neg ψ))) :=
    h.imp_trans (h.form_neg hφ) (h.form_imp _ _ hφ h.form_fls) (h.form_imp _ _ hφ (h.form_neg hψ))
      (h.form_neg hφ)
      (h.mp _ _ (h.ex_falso (h.form_neg hψ)) (h.imp_comp hφ h.form_fls (h.form_neg hψ)))
  have hcontra : V (b.imp (b.imp (b.imp φ (b.neg ψ)) b.fls) (b.imp (b.neg φ) b.fls)) :=
    h.mp _ _ h1 (h.mp _ _ (h.imp_comp (h.form_neg hφ) (h.form_imp _ _ hφ (h.form_neg hψ)) h.form_fls)
      (h.imp_flip (h.form_conj hφ hψ)
        (h.form_imp _ _ (h.form_neg hφ) (h.form_imp _ _ hφ (h.form_neg hψ)))
        (h.form_neg (h.form_neg hφ))))
  exact h.imp_trans (h.form_conj hφ hψ) (h.form_neg (h.form_neg hφ)) hφ hcontra (h.dne φ hφ)

theorem Closed.conj_right {φ ψ : U} (hφ : b.Form V φ) (hψ : b.Form V ψ) :
    V (b.imp (b.conj φ ψ) ψ) := by
  have h1 : V (b.imp (b.neg ψ) (b.imp φ (b.neg ψ))) := h.k_ax (b.neg ψ) φ (h.form_neg hψ) hφ
  have hcontra : V (b.imp (b.conj φ ψ) (b.neg (b.neg ψ))) :=
    h.mp _ _ h1 (h.mp _ _ (h.imp_comp (h.form_neg hψ) (h.form_imp _ _ hφ (h.form_neg hψ)) h.form_fls)
      (h.imp_flip (h.form_conj hφ hψ)
        (h.form_imp _ _ (h.form_neg hψ) (h.form_imp _ _ hφ (h.form_neg hψ)))
        (h.form_neg (h.form_neg hψ))))
  exact h.imp_trans (h.form_conj hφ hψ) (h.form_neg (h.form_neg hψ)) hψ hcontra (h.dne ψ hψ)

/-- Set-level export/import via `L` follows directly from `order_in`/`order_out`. -/
theorem Closed.set_export (L p q : U)
    (hv : V (b.all (b.atom (b.dot p (b.dot L b.hd)) (b.dot q (b.dot L b.hd))))) :
    b.le (b.dot p L) (b.dot q L) := by
  have hi := h.mp _ _ hv (h.inst _ b.i (h.form_atom _ _))
  rw [b.atom_dot, b.assoc, b.assoc, b.assoc, b.assoc, Basis.plug, b.hd_push, b.right] at hi
  exact h.order_out _ _ hi

theorem Closed.set_import (L p q : U) (hle : b.le (b.dot p L) (b.dot q L)) :
    V (b.all (b.atom (b.dot p (b.dot L b.hd)) (b.dot q (b.dot L b.hd)))) := by
  have ha := h.sub _ b.hd (h.order_in _ _ hle)
  rw [b.atom_dot, b.assoc, b.assoc] at ha
  exact h.gen _ ha

end Derived

/-! ## Concrete `Completion` instance and exact soundness model -/

open Cut.OpenModel (abstractBody body_at)
open PartrecCompiler (num addC mulC add_num mul_num)

local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)
local notation "C" => embed (Algebra.denote Term.c)
local notation "PR" => embed (Algebra.denote Term.pair)
local notation "INR" => embed (Algebra.denote Term.inr)

noncomputable def concrete : Basis Completion where
  ap := app
  dot := comp
  sub x := app (app S x)
  le := (· ≤ ·)
  i := I
  k := K
  ci := app C I
  pr := PR
  unc := embed abstractBody
  bot := BOT
  top := TOP
  zero := embed (num 0)
  inr := INR
  add := embed addC
  mul := embed mulC
  natCast := embed DiscreteTestable.nat.cast
  natTest := embed DiscreteTestable.nat.test
  natGuard := embed Completion.natGuard
  le_refl _ := _root_.le_rfl
  left x := by apply ext_app; intro t; rw [comp_apply, identity_apply]
  right := Cut.Basis.concrete.right
  assoc := Cut.Basis.concrete.assoc
  distribute := Cut.Basis.concrete.distribute
  constant := Cut.Basis.concrete.constant
  fst := Cut.Basis.concrete.fst
  snd := Cut.Basis.concrete.snd
  under := Cut.Basis.concrete.under

/-- Strictly positive inductive decoder for the three tag-free formula shapes. -/
inductive Decodes : Completion → Prop → Prop where
  | atom (p q : Completion) : Decodes (app K (pair p q)) (p ≤ q)
  | imp {a b : Completion} {P Q : Prop} :
      Decodes a P → Decodes b Q → Decodes (pair a b) (P → Q)
  | all {f : Completion} {P : Completion → Prop} :
      (∀ x : Completion, Decodes (app f x) (P x)) →
      Decodes (app K (app K f)) (∀ x : Completion, P x)

theorem Decodes.unique {v : Completion} {P Q : Prop}
    (h1 : Decodes v P) (h2 : Decodes v Q) : P = Q := by
  induction h1 generalizing Q with
  | atom p q =>
    generalize he : app K (pair p q) = z at h2
    cases h2 with
    | atom p' q' =>
      obtain ⟨rfl, rfl⟩ := Cut.OpenModel.pair_eq.mp (Cut.Sections.const_inj he)
      rfl
    | imp _ _ => exact (Cut.Sections.const_ne_pair _ _ _ he).elim
    | all _ => exact (Cut.Sections.const_ne_pair _ _ _ (Cut.Sections.const_inj he).symm).elim
  | imp ha hb iha ihb =>
    generalize he : pair _ _ = z at h2
    cases h2 with
    | atom _ _ => exact (Cut.Sections.const_ne_pair _ _ _ he.symm).elim
    | imp ha' hb' =>
      obtain ⟨rfl, rfl⟩ := Cut.OpenModel.pair_eq.mp he
      rw [iha ha', ihb hb']
    | all _ => exact (Cut.Sections.const_ne_pair _ _ _ he.symm).elim
  | all hf ih =>
    generalize he : app K (app K _) = z at h2
    cases h2 with
    | atom _ _ => exact (Cut.Sections.const_ne_pair _ _ _ (Cut.Sections.const_inj he)).elim
    | imp _ _ => exact (Cut.Sections.const_ne_pair _ _ _ he).elim
    | all hf' =>
      have e : _ = _ := Cut.Sections.const_inj (Cut.Sections.const_inj he)
      subst e
      exact congrArg (fun g : Completion → Prop => ∀ x, g x) (funext fun x => ih x (hf' x))

/-- Semantic truth of an open formula in `Completion`: non-vacuous decoding and
truth at every completed environment. -/
def Valid (φ : Completion) : Prop :=
  ∀ e : Completion, ∃ P : Prop, Decodes (app φ e) P ∧ P

theorem push_at (x y e : Completion) :
    app (concrete.push x y) e = pair (app x e) (app y e) :=
  Cut.OpenModel.push_at x y e

theorem hd_pair (x y : Completion) :
    app concrete.hd (pair x y) = x := Cut.OpenModel.hd_pair x y

theorem tl_pair (x y : Completion) :
    app concrete.tl (pair x y) = y := Cut.OpenModel.tl_pair x y

theorem v0_at (x y : Completion) :
    app concrete.v0 (pair x y) = x := hd_pair x y

theorem v1_at (x y z : Completion) :
    app concrete.v1 (pair x (pair y z)) = y := by
  change app (comp concrete.hd concrete.tl) (pair x (pair y z)) = y
  rw [comp_apply, tl_pair, hd_pair]

theorem zeroT_at (e : Completion) :
    app concrete.zeroT e = embed (num 0) := k_apply _ _

theorem succT_at (a e : Completion) :
    app (concrete.succT a) e = app INR (app a e) := comp_apply _ _ _

theorem addT_at (a b e : Completion) :
    app (concrete.addT a b) e = app (app (embed addC) (app a e)) (app b e) := by
  change app (app (app S (comp (embed addC) a)) b) e = _
  rw [subs_apply, comp_apply]

theorem mulT_at (a b e : Completion) :
    app (concrete.mulT a b) e = app (app (embed mulC) (app a e)) (app b e) := by
  change app (app (app S (comp (embed mulC) a)) b) e = _
  rw [subs_apply, comp_apply]

theorem atom_at (p q e : Completion) :
    app (concrete.atom p q) e = app K (pair (app p e) (app q e)) := by
  change app (comp K (concrete.push p q)) e = _
  rw [comp_apply, push_at]

theorem imp_at (φ ψ e : Completion) :
    app (concrete.imp φ ψ) e = pair (app φ e) (app ψ e) := push_at φ ψ e

theorem all_at (φ e : Completion) :
    app (concrete.all φ) e = app K (app K (app (app (embed abstractBody) φ) e)) := by
  change app (comp K (comp K (app (embed abstractBody) φ))) e = _
  rw [comp_apply, comp_apply]

theorem form_iff (φ : Completion) :
    concrete.Form Valid φ ↔ ∀ e, ∃ P, Decodes (app φ e) P := by
  constructor
  · intro h e
    obtain ⟨R, hR, _⟩ := h e
    rw [imp_at] at hR
    generalize he : pair (app φ e) (app φ e) = z at hR
    cases hR with
    | imp hP _ =>
      obtain ⟨rfl, _⟩ := Cut.OpenModel.pair_eq.mp he
      exact ⟨_, hP⟩
    | atom _ _ => exact (Cut.Sections.const_ne_pair _ _ _ he.symm).elim
    | all _ => exact (Cut.Sections.const_ne_pair _ _ _ he.symm).elim
  · intro h e
    obtain ⟨P, hP⟩ := h e
    exact ⟨P → P, by rw [imp_at]; exact .imp hP hP, id⟩

theorem decodes_fls (e : Completion) : Decodes (app concrete.fls e) False := by
  have hne : ¬ TOP ≤ BOT := fun h =>
    Behavior.bot_ne_top (embedding.injective (le_antisymm (embed_bot_le _) h))
  rw [Basis.fls, atom_at]
  change Decodes (app K (pair (app (app K TOP) e) (app (app K BOT) e))) False
  rw [k_apply, k_apply]
  have e' : (TOP ≤ BOT) = False := propext ⟨hne, False.elim⟩
  exact e' ▸ Decodes.atom TOP BOT

theorem decodes_neg {φ e : Completion} {P : Prop} (h : Decodes (app φ e) P) :
    Decodes (app (concrete.neg φ) e) (¬ P) := by
  rw [Basis.neg, imp_at]
  exact .imp h (decodes_fls e)

theorem decodes_conj {φ ψ e : Completion} {P Q : Prop}
    (h1 : Decodes (app φ e) P) (h2 : Decodes (app ψ e) Q) :
    Decodes (app (concrete.conj φ ψ) e) (P ∧ Q) := by
  have he : (¬ (P → ¬ Q)) = (P ∧ Q) := propext
    ⟨fun h => ⟨Classical.byContradiction fun hp => h (fun a => (hp a).elim),
      Classical.byContradiction fun hq => h (fun _ => hq)⟩,
     fun ⟨hp, hq⟩ f => f hp hq⟩
  rw [← he, Basis.conj]
  exact decodes_neg (by rw [imp_at]; exact .imp h1 (decodes_neg h2))

theorem decodes_iff {φ ψ e : Completion} {P Q : Prop}
    (h1 : Decodes (app φ e) P) (h2 : Decodes (app ψ e) Q) :
    Decodes (app (concrete.iff φ ψ) e) (P ↔ Q) := by
  have he : ((P → Q) ∧ (Q → P)) = (P ↔ Q) := propext ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [← he, Basis.iff]
  exact decodes_conj (by rw [imp_at]; exact .imp h1 h2) (by rw [imp_at]; exact .imp h2 h1)

theorem decodes_eq (a x e : Completion) :
    Decodes (app (concrete.eq a x) e) (app a e = app x e) := by
  have he : (app a e ≤ app x e ∧ app x e ≤ app a e) = (app a e = app x e) :=
    propext ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => h ▸ ⟨le_rfl, le_rfl⟩⟩
  rw [← he, Basis.eq]
  exact decodes_conj (by rw [atom_at]; exact .atom _ _) (by rw [atom_at]; exact .atom _ _)

theorem decodes_mem (a x e : Completion) :
    Decodes (app (concrete.mem a x) e) (app (app x e) (app a e) = BOT) := by
  have he : (app (app x e) (app a e) ≤ BOT) = (app (app x e) (app a e) = BOT) :=
    propext ⟨fun h => le_antisymm h (embed_bot_le _), fun h => h.le⟩
  rw [← he, Basis.mem, atom_at]
  change Decodes (app K (pair (app (app (app S x) a) e) (app (app K BOT) e))) _
  rw [subs_apply, k_apply]
  exact .atom _ _

private theorem natCast_extensive (x : Completion) : x ≤ app (embed DiscreteTestable.nat.cast) x := by
  refine (iSup_embed_below x).ge.trans (iSup_le fun b => ?_)
  have h := DiscreteTestable.nat.toTestable.isClosure.extensive b.val
  exact ((embed_le_iff _ _).mpr h).trans (embed_app_le le_rfl b.property)

theorem decodes_isNum (a e : Completion) :
    Decodes (app (concrete.isNum a) e) (Cut.number (app a e)) := by
  have he : (app (embed DiscreteTestable.nat.cast) (app a e) ≤ app a e ∧
      app (embed DiscreteTestable.nat.test) (app a e) = I) = Cut.number (app a e) := by
    apply propext
    unfold Cut.number
    exact and_congr ⟨fun h => le_antisymm h (natCast_extensive _), fun h => h.le⟩ Iff.rfl
  rw [← he, Basis.isNum]
  refine decodes_conj ?_ ?_
  · rw [atom_at]; change Decodes (app K (pair (app (comp _ a) e) _)) _
    rw [comp_apply]; exact .atom _ _
  · have h := decodes_eq (concrete.dot concrete.natTest a) (concrete.ap concrete.k concrete.i) e
    have h1 : app (concrete.dot concrete.natTest a) e = app (embed DiscreteTestable.nat.test) (app a e) :=
      comp_apply _ _ _
    have h2 : app (concrete.ap concrete.k concrete.i) e = I := k_apply _ _
    rwa [h1, h2] at h

theorem decodes_allN {φ e : Completion} {P : Completion → Prop}
    (h : ∀ x, Decodes (app φ (pair x e)) (P x)) :
    Decodes (app (concrete.allN φ) e) (∀ n : ℕ, P (embed (num n))) := by
  have he : (∀ x : Completion, Cut.number x → P x) = (∀ n : ℕ, P (embed (num n))) := by
    apply propext
    constructor
    · intro hx n; exact hx _ ((Cut.number_iff _).mpr ⟨n, rfl⟩)
    · intro hn x hx; obtain ⟨n, rfl⟩ := (Cut.number_iff x).mp hx; exact hn n
  rw [← he, Basis.allN, all_at]
  refine Decodes.all fun x => ?_
  rw [body_at, imp_at]
  have hn := decodes_isNum concrete.hd (pair x e)
  rw [hd_pair] at hn
  exact .imp hn (h x)

theorem decodes_existsS {φ e : Completion} {P : Completion → Prop}
    (h : ∀ x, Decodes (app φ (pair x e)) (P x)) :
    Decodes (app (concrete.existsS φ) e) (∃ x : Completion, P x) := by
  have he : (¬ ∀ x : Completion, ¬ P x) = (∃ x : Completion, P x) := propext not_forall_not
  rw [← he, Basis.existsS]
  refine decodes_neg ?_
  rw [all_at]
  refine Decodes.all fun x => ?_
  rw [body_at]
  exact decodes_neg (h x)

/-- Soundness of the carrier-independent fragment. -/
theorem logic_checked : concrete.Logic Valid := by
  constructor
  -- order_in
  · intro p q hpq e
    exact ⟨app p e ≤ app q e, by rw [atom_at]; exact .atom _ _, app_mono hpq le_rfl⟩
  -- order_out
  · intro p q hv
    apply le_of_app_le
    intro e
    obtain ⟨P, hP, hp⟩ := hv e
    rw [atom_at] at hP
    exact (Decodes.unique (.atom (app p e) (app q e)) hP) ▸ hp
  -- form_atom
  · intro p q
    rw [form_iff]
    intro e
    exact ⟨_, by rw [atom_at]; exact .atom _ _⟩
  -- form_imp
  · intro φ ψ hφ hψ
    rw [form_iff] at hφ hψ ⊢
    intro e
    obtain ⟨P, hP⟩ := hφ e
    obtain ⟨Q, hQ⟩ := hψ e
    exact ⟨P → Q, by rw [imp_at]; exact .imp hP hQ⟩
  -- form_all
  · intro φ hφ
    rw [form_iff] at hφ ⊢
    intro e
    choose P hP using fun x => hφ (pair x e)
    exact ⟨∀ x, P x, by rw [all_at]; exact .all fun x => by rw [body_at]; exact hP x⟩
  -- sub
  · intro φ s hv e
    change ∃ P, Decodes (app (comp φ s) e) P ∧ P
    rw [comp_apply]
    exact hv (app s e)
  -- mp
  · intro φ ψ hφ hψ e
    obtain ⟨P, hP, hp⟩ := hφ e
    obtain ⟨R, hR, hr⟩ := hψ e
    rw [imp_at] at hR
    generalize he : pair (app φ e) (app ψ e) = z at hR
    cases hR with
    | imp hP' hQ =>
      obtain ⟨rfl, rfl⟩ := Cut.OpenModel.pair_eq.mp he
      have e' := Decodes.unique hP hP'
      exact ⟨_, hQ, hr (e' ▸ hp)⟩
    | atom _ _ => exact (Cut.Sections.const_ne_pair _ _ _ he.symm).elim
    | all _ => exact (Cut.Sections.const_ne_pair _ _ _ he.symm).elim
  -- k_ax
  · intro φ ψ hφ hψ e
    rw [form_iff] at hφ hψ
    obtain ⟨P, hP⟩ := hφ e
    obtain ⟨Q, hQ⟩ := hψ e
    exact ⟨P → Q → P, by rw [imp_at, imp_at]; exact .imp hP (.imp hQ hP), fun p _ => p⟩
  -- s_ax
  · intro φ w hφ h1 h2 e
    rw [form_iff] at hφ h1 h2
    obtain ⟨P, hP⟩ := hφ e
    obtain ⟨Q, hQ⟩ := h1 e
    obtain ⟨R, hR⟩ := h2 e
    exact ⟨(P → Q → R) → (P → Q) → (P → R),
      by simp only [imp_at]; exact .imp (.imp hP (.imp hQ hR)) (.imp (.imp hP hQ) (.imp hP hR)),
      fun f g p => f p (g p)⟩
  -- dne
  · intro φ hφ e
    rw [form_iff] at hφ
    obtain ⟨P, hP⟩ := hφ e
    exact ⟨¬ ¬ P → P, by rw [imp_at]; exact .imp (decodes_neg (decodes_neg hP)) hP,
      Classical.byContradiction⟩
  -- gen
  · intro φ hv e
    choose P hP using fun x => hv (pair x e)
    exact ⟨∀ x, P x, by rw [all_at]; exact .all fun x => by rw [body_at]; exact (hP x).1,
      fun x => (hP x).2⟩
  -- inst
  · intro φ t hφ e
    rw [form_iff] at hφ
    choose P hP using fun x => hφ (pair x e)
    refine ⟨(∀ x, P x) → P (app t e), ?_, fun h => h (app t e)⟩
    rw [imp_at, all_at]
    refine .imp (.all fun x => by rw [body_at]; exact hP x) ?_
    change Decodes (app (comp φ (concrete.plug t)) e) _
    rw [comp_apply, Basis.plug, push_at, concrete, identity_apply]
    exact hP (app t e)
  -- vac
  · intro φ hφ e
    rw [form_iff] at hφ
    obtain ⟨P, hP⟩ := hφ e
    refine ⟨P → ∀ _ : Completion, P, ?_, fun p _ => p⟩
    rw [imp_at, all_at]
    refine .imp hP (.all fun x => ?_)
    rw [body_at]
    change Decodes (app (comp φ concrete.tl) (pair x e)) P
    rw [comp_apply, tl_pair]
    exact hP
  -- dist_all
  · intro φ ψ hφ hψ e
    rw [form_iff] at hφ hψ
    choose P hP using fun x => hφ (pair x e)
    choose Q hQ using fun x => hψ (pair x e)
    refine ⟨(∀ x, P x → Q x) → (∀ x, P x) → (∀ x, Q x), ?_, fun f g x => f x (g x)⟩
    rw [imp_at, imp_at, all_at, all_at, all_at]
    exact .imp (.all fun x => by rw [body_at, imp_at]; exact .imp (hP x) (hQ x))
      (.imp (.all fun x => by rw [body_at]; exact hP x)
        (.all fun x => by rw [body_at]; exact hQ x))
  -- leibniz
  · intro φ w hφ e
    rw [form_iff] at hφ
    let a := concrete.dot concrete.hd w
    let x := concrete.dot concrete.tl w
    obtain ⟨P, hP⟩ := hφ (pair (app a e) e)
    obtain ⟨Q, hQ⟩ := hφ (pair (app x e) e)
    refine ⟨app a e = app x e → P → Q, ?_, fun heq hp => ?_⟩
    · rw [imp_at, imp_at]
      refine .imp (decodes_eq a x e) (.imp ?_ ?_)
      · change Decodes (app (comp φ (concrete.plug a)) e) P
        rw [comp_apply, Basis.plug, push_at, concrete, identity_apply]; exact hP
      · change Decodes (app (comp φ (concrete.plug x)) e) Q
        rw [comp_apply, Basis.plug, push_at, concrete, identity_apply]; exact hQ
    · rw [heq] at hP
      exact (Decodes.unique hP hQ) ▸ hp

/-- Soundness of the entire shallow Horn calculus in `Completion`. -/
theorem checked : concrete.Closed Valid := by
  constructor
  · exact logic_checked
  · trivial
  -- nat_in
  · intro p q hle e
    refine ⟨∀ n : ℕ, app p (embed (num n)) ≤ app q (embed (num n)), ?_, ?_⟩
    · refine decodes_allN (P := fun x => app p x ≤ app q x) fun x => ?_
      rw [atom_at]
      change Decodes (app K (pair (app (comp p concrete.hd) (pair x e))
        (app (comp q concrete.hd) (pair x e)))) _
      rw [comp_apply, comp_apply, hd_pair]
      exact .atom _ _
    · exact natGuard_le.mp hle
  -- nat_out
  · intro p q hv
    change app (embed Completion.natGuard) p ≤ app (embed Completion.natGuard) q
    rw [natGuard_le]
    obtain ⟨P, hP, hp⟩ := hv BOT
    have hd : Decodes (app (concrete.allN (concrete.atom (concrete.dot p concrete.hd)
        (concrete.dot q concrete.hd))) BOT)
        (∀ n : ℕ, app p (embed (num n)) ≤ app q (embed (num n))) := by
      refine decodes_allN (P := fun x => app p x ≤ app q x) fun x => ?_
      rw [atom_at]
      change Decodes (app K (pair (app (comp p concrete.hd) (pair x BOT))
        (app (comp q concrete.hd) (pair x BOT)))) _
      rw [comp_apply, comp_apply, hd_pair]
      exact .atom _ _
    exact (Decodes.unique hd hP) ▸ hp
  -- comprehension (1 free variable!)
  · intro φ hφ e
    rw [form_iff] at hφ
    choose P hP using fun u => hφ (pair u e)
    refine ⟨∃ x : Completion, ∀ n : ℕ, app x (embed (num n)) = BOT ↔ P (embed (num n)), ?_, ?_⟩
    · refine decodes_existsS fun x =>
        decodes_allN (P := fun u => app x u = BOT ↔ P u) fun u => ?_
      refine decodes_iff ?_ ?_
      · have hm := decodes_mem concrete.v0 concrete.v1 (pair u (pair x e))
        rwa [v0_at, v1_at] at hm
      · change Decodes (app (comp φ (concrete.push concrete.hd
          (concrete.dot concrete.tl concrete.tl))) (pair u (pair x e))) _
        rw [comp_apply, push_at, hd_pair]
        change Decodes (app φ (pair u (app (comp concrete.tl concrete.tl) (pair u (pair x e))))) _
        rw [comp_apply, tl_pair, tl_pair]
        exact hP u
    · refine ⟨Kernel.reprSet {n : ℕ | P (embed (num n))}, fun n => ?_⟩
      change n ∈ Kernel.extent (Kernel.reprSet {n : ℕ | P (embed (num n))}) ↔ _
      rw [Kernel.extent_repr]
      rfl
  -- set_induct
  · intro e
    refine ⟨∀ x : Completion, app x (embed (num 0)) = BOT →
        (∀ n : ℕ, app x (embed (num n)) = BOT → app x (app INR (embed (num n))) = BOT) →
        ∀ n : ℕ, app x (embed (num n)) = BOT, ?_, fun x h0 hs n => ?_⟩
    · rw [Basis.setInductAxiom, all_at]
      refine .all fun x => ?_
      rw [body_at, imp_at, imp_at]
      refine .imp ?_ (.imp ?_ ?_)
      · have hm := decodes_mem concrete.zeroT concrete.v0 (pair x e)
        rwa [zeroT_at, v0_at] at hm
      · refine decodes_allN (P := fun u => app x u = BOT → app x (app INR u) = BOT) fun u => ?_
        rw [imp_at]
        have hm1 := decodes_mem concrete.v0 concrete.v1 (pair u (pair x e))
        have hm2 := decodes_mem (concrete.succT concrete.v0) concrete.v1 (pair u (pair x e))
        rw [v0_at, v1_at] at hm1
        rw [succT_at, v0_at, v1_at] at hm2
        exact .imp hm1 hm2
      · refine decodes_allN (P := fun u => app x u = BOT) fun u => ?_
        have hm := decodes_mem concrete.v0 concrete.v1 (pair u (pair x e))
        rwa [v0_at, v1_at] at hm
    · induction n with
      | zero => exact h0
      | succ n ih =>
        have hstep := hs n ih
        rwa [app_embed] at hstep
  -- num_zero
  · intro e
    refine ⟨Cut.number (embed (num 0)), ?_, (Cut.number_iff _).mpr ⟨0, rfl⟩⟩
    have hn := decodes_isNum concrete.zeroT e
    rwa [zeroT_at] at hn
  -- num_succ
  · intro e
    refine ⟨∀ n : ℕ, Cut.number (app INR (embed (num n))), ?_, fun n => ?_⟩
    · refine decodes_allN (P := fun u => Cut.number (app INR u)) fun u => ?_
      have hn := decodes_isNum (concrete.succT concrete.v0) (pair u e)
      rwa [succT_at, v0_at] at hn
    · exact (Cut.number_iff _).mpr ⟨n + 1, by rw [app_embed]; rfl⟩
  -- num_add
  · intro e
    refine ⟨∀ m n : ℕ, Cut.number (app (app (embed addC) (embed (num m))) (embed (num n))), ?_,
      fun m n => (Cut.number_iff _).mpr ⟨m + n, by rw [app_embed, app_embed, add_num]⟩⟩
    refine decodes_allN (P := fun x => ∀ n : ℕ, Cut.number (app (app (embed addC) x) (embed (num n))))
      fun x => decodes_allN (P := fun y => Cut.number (app (app (embed addC) x) y)) fun y => ?_
    have hn := decodes_isNum (concrete.addT concrete.v1 concrete.v0) (pair y (pair x e))
    rwa [addT_at, v1_at, v0_at] at hn
  -- num_mul
  · intro e
    refine ⟨∀ m n : ℕ, Cut.number (app (app (embed mulC) (embed (num m))) (embed (num n))), ?_,
      fun m n => (Cut.number_iff _).mpr ⟨m * n, by rw [app_embed, app_embed, mul_num]⟩⟩
    refine decodes_allN (P := fun x => ∀ n : ℕ, Cut.number (app (app (embed mulC) x) (embed (num n))))
      fun x => decodes_allN (P := fun y => Cut.number (app (app (embed mulC) x) y)) fun y => ?_
    have hn := decodes_isNum (concrete.mulT concrete.v1 concrete.v0) (pair y (pair x e))
    rwa [mulT_at, v1_at, v0_at] at hn
  -- disjoint
  · intro e
    refine ⟨∀ n : ℕ, ¬ (app INR (embed (num n)) = embed (num 0)), ?_, fun n h => ?_⟩
    · refine decodes_allN (P := fun u => ¬ (app INR u = embed (num 0))) fun u => decodes_neg ?_
      have he := decodes_eq (concrete.succT concrete.v0) concrete.zeroT (pair u e)
      rwa [succT_at, v0_at, zeroT_at] at he
    · rw [app_embed] at h
      exact Nat.succ_ne_zero n (Cut.num_inj h)
  -- injective
  · intro e
    refine ⟨∀ m n : ℕ, app INR (embed (num m)) = app INR (embed (num n)) →
        embed (num m) = embed (num n), ?_, fun m n h => ?_⟩
    · refine decodes_allN (P := fun x => ∀ n : ℕ, app INR x = app INR (embed (num n)) → x = embed (num n))
        fun x => decodes_allN (P := fun y => app INR x = app INR y → x = y) fun y => ?_
      rw [imp_at]
      have h1 := decodes_eq (concrete.succT concrete.v1) (concrete.succT concrete.v0) (pair y (pair x e))
      have h2 := decodes_eq concrete.v1 concrete.v0 (pair y (pair x e))
      rw [succT_at, succT_at, v1_at, v0_at] at h1
      rw [v1_at, v0_at] at h2
      exact .imp h1 h2
    · rw [app_embed, app_embed] at h
      exact congrArg (fun k => embed (num k)) (Nat.succ.inj (Cut.num_inj h))
  -- add_zero
  · intro e
    refine ⟨∀ n : ℕ, app (app (embed addC) (embed (num n))) (embed (num 0)) = embed (num n), ?_,
      fun n => by rw [app_embed, app_embed, add_num, Nat.add_zero]⟩
    refine decodes_allN (P := fun u => app (app (embed addC) u) (embed (num 0)) = u) fun u => ?_
    have he := decodes_eq (concrete.addT concrete.v0 concrete.zeroT) concrete.v0 (pair u e)
    rwa [addT_at, v0_at, zeroT_at] at he
  -- add_succ
  · intro e
    refine ⟨∀ m n : ℕ, app (app (embed addC) (embed (num m))) (app INR (embed (num n))) =
        app INR (app (app (embed addC) (embed (num m))) (embed (num n))), ?_, fun m n => by
      simp only [app_embed]
      change embed (Behavior.app (Behavior.app addC (num m)) (num (n + 1))) =
        embed (Behavior.app (Algebra.denote Term.inr) (Behavior.app (Behavior.app addC (num m)) (num n)))
      rw [add_num, add_num]; rfl⟩
    refine decodes_allN (P := fun x => ∀ n : ℕ, app (app (embed addC) x) (app INR (embed (num n))) =
        app INR (app (app (embed addC) x) (embed (num n)))) fun x =>
      decodes_allN (P := fun y => app (app (embed addC) x) (app INR y) =
        app INR (app (app (embed addC) x) y)) fun y => ?_
    have he := decodes_eq (concrete.addT concrete.v1 (concrete.succT concrete.v0))
      (concrete.succT (concrete.addT concrete.v1 concrete.v0)) (pair y (pair x e))
    rwa [addT_at, succT_at, succT_at, addT_at, v1_at, v0_at] at he
  -- mul_zero
  · intro e
    refine ⟨∀ n : ℕ, app (app (embed mulC) (embed (num n))) (embed (num 0)) = embed (num 0), ?_,
      fun n => by rw [app_embed, app_embed, mul_num, Nat.mul_zero]⟩
    refine decodes_allN (P := fun u => app (app (embed mulC) u) (embed (num 0)) = embed (num 0)) fun u => ?_
    have he := decodes_eq (concrete.mulT concrete.v0 concrete.zeroT) concrete.zeroT (pair u e)
    rwa [mulT_at, v0_at, zeroT_at] at he
  -- mul_succ
  · intro e
    refine ⟨∀ m n : ℕ, app (app (embed mulC) (embed (num m))) (app INR (embed (num n))) =
        app (app (embed addC) (app (app (embed mulC) (embed (num m))) (embed (num n)))) (embed (num m)),
      ?_, fun m n => by
      simp only [app_embed]
      change embed (Behavior.app (Behavior.app mulC (num m)) (num (n + 1))) =
        embed (Behavior.app (Behavior.app addC (Behavior.app (Behavior.app mulC (num m)) (num n))) (num m))
      rw [mul_num, mul_num, add_num, Nat.mul_succ]⟩
    refine decodes_allN (P := fun x => ∀ n : ℕ, app (app (embed mulC) x) (app INR (embed (num n))) =
        app (app (embed addC) (app (app (embed mulC) x) (embed (num n)))) x) fun x =>
      decodes_allN (P := fun y => app (app (embed mulC) x) (app INR y) =
        app (app (embed addC) (app (app (embed mulC) x) y)) x) fun y => ?_
    have he := decodes_eq (concrete.mulT concrete.v1 (concrete.succT concrete.v0))
      (concrete.addT (concrete.mulT concrete.v1 concrete.v0) concrete.v1) (pair y (pair x e))
    rwa [mulT_at, succT_at, addT_at, mulT_at, v1_at, v0_at] at he

end Basis
end Hstar.Observation.Completion.Shallow
