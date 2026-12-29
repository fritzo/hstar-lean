module

public import Hstar.Oracle.ShallowCanaries
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.KernelOrder

/-! # Two-level compressed shallow algebra

Compresses the shallow second-order arithmetic calculus in `ShallowLogic.lean`
into a two-level system:

1. **Algebraic atomic layer (`LESS`, `JOIN`, `PAIR`, `COMP`):**
   - Finite conjunctions of order comparisons collapse into a single `atom`
     via pair-order monotonicity (`pair_le_iff`, `push_le_iff`):
     - `eqP a c := atom [a, c] [c, a]` (1 atom, replacing 4 nested `imp`s / 2 `fls`s).
     - `isNumP a := atom [natCast ∘ a, [natTest ∘ a, K I]] [a, [K I, natTest ∘ a]]`
       (1 atom, replacing 9 nested `imp`s / 6 `fls`s).
     - `allNP φ := all (imp (isNumP hd) φ)`.
   - Zero-kernel conjunction (`JOIN`) and implication (`DIV ∘ p` via `LESS` +
     `COMP`) bridge directly to `Valid (mem _ _)`, requiring zero `imp`
     constructors for kernel implications (`valid_mem_and`, `valid_mem_imp`,
     `valid_mem_imp2`).
2. **Hilbert-free positive structural & induction layer (`Basis.Compressed`):**
   - Replaces Hilbert `k_ax`/`s_ax`/`dne` and comprehension-based induction
     with direct `imp_trans`, `imp_swap`, `imp_S`, `imp_C`, `imp_under`,
     `gen_allNP`, `ctx_gen_allNP`, `allNP_inst`, `allNP_inst_self`,
     `allNP_vac_imp`, `nat_induct`, `ctx_induct`, and `leibniz_isNumP`, using
     zero `neg`/`fls`/`conj`/`comprehension` and eliminating `Form` premises
     wherever `Valid` premises already guarantee decoding.
   - Proved sound in `Completion` (`Compressed.checked`) and conservatively
     derivable from `Shallow.Basis.Closed` plus three 2-variable pair-order
     laws and three well-formedness inversions (`Compressed.ofClosed`),
     preserving full $Z_2$ strength (`Hstar.Power.Deriv .full`).
3. **Compressed Ackermann canary (`ack_total_p`, `ack_row_export_p`,
   `ackFix_row_guard_p`, `ackFix_total_from_compressed`):**
   - Proves Ackermann totality and guarded `natGuard` export purely in the
     positive `Compressed` layer using only `atom`, `imp`, and `allNP`
     (zero `neg`, `fls`, `conj`, or `comprehension`).
-/

@[expose] public section
namespace Hstar.Observation.Completion.Shallow

open Basis (concrete Valid Decodes checked push_at hd_pair tl_pair v0_at v1_at
  zeroT_at succT_at atom_at imp_at all_at form_iff
  decodes_eq decodes_isNum decodes_allN)

/-! ## Priority 1: Pair-order single-atom connectives on any `Basis` -/

namespace Basis
variable {U : Type} (b : Basis U)

/-- Pair-order conjunction of two atoms `[a, c] ≤ [b', d]`. -/
def atomConj (a c b' d : U) : U := b.atom (b.push a c) (b.push b' d)

/-- Single-atom equality via pair-order conjunction: `[a, c] ≤ [c, a]`. -/
def eqP (a c : U) : U := b.atom (b.push a c) (b.push c a)

/-- Single-atom Scott-numeral predicate via pair-order conjunction:
`[natCast ∘ a, [natTest ∘ a, K I]] ≤ [a, [K I, natTest ∘ a]]`. -/
def isNumP (a : U) : U :=
  b.atom
    (b.push (b.dot b.natCast a) (b.push (b.dot b.natTest a) (b.ap b.k b.i)))
    (b.push a (b.push (b.ap b.k b.i) (b.dot b.natTest a)))

/-- Bounded numerical universal quantifier using single-atom `isNumP`. -/
def allNP (φ : U) : U := b.all (b.imp (b.isNumP b.hd) φ)

theorem eqP_dot (a c s : U) : b.dot (b.eqP a c) s = b.eqP (b.dot a s) (b.dot c s) := by
  simp only [eqP, b.atom_dot, b.push_dot]

theorem isNumP_dot (a s : U) : b.dot (b.isNumP a) s = b.isNumP (b.dot a s) := by
  simp only [isNumP, b.atom_dot, b.push_dot, b.assoc, b.constant]

theorem allNP_dot (φ s : U) : b.dot (b.allNP φ) s = b.allNP (b.dot φ (b.lift s)) := by
  simp only [allNP, b.all_dot, b.imp_dot, b.isNumP_dot, lift, b.hd_push]

/-! ## Priority 2: Pair-order laws, well-formedness inversions, and `Compressed` -/

/-- Three 2-variable open pair-order laws linking `atom [a, c] [b, d]` to its
projections inside `Valid`. -/
structure PairOrder (V : U → Prop) : Prop where
  atom_fst : ∀ p q, V (b.imp (b.atom p q) (b.atom (b.dot b.hd p) (b.dot b.hd q)))
  atom_snd : ∀ p q, V (b.imp (b.atom p q) (b.atom (b.dot b.tl p) (b.dot b.tl q)))
  atom_push : ∀ p q, V (b.imp (b.atom (b.dot b.hd p) (b.dot b.hd q))
    (b.imp (b.atom (b.dot b.tl p) (b.dot b.tl q))
      (b.atom (b.push (b.dot b.hd p) (b.dot b.tl p))
        (b.push (b.dot b.hd q) (b.dot b.tl q)))))

/-- Three 1- to 2-variable well-formedness inversions holding unconditionally
for `Valid` in `Completion`, justifying elimination of redundant `Form`
premises on rules whose `Valid` premises already guarantee decoding. -/
structure WellFormedInv (V : U → Prop) : Prop where
  form_of_valid : ∀ φ, V φ → b.Form V φ
  form_imp_left : ∀ a c, b.Form V (b.imp a c) → b.Form V a
  form_imp_right : ∀ a c, b.Form V (b.imp a c) → b.Form V c

/-- Positive, Hilbert-free two-level calculus with single-atom `eqP`/`isNumP`,
direct structural cut/swap/S/weakening, direct quantified induction, and direct
bidirectional `LESS`/`natGuard` bridges. Uses zero `neg`, `fls`, `conj`, or
`comprehension`, and eliminates `Form` premises wherever `Valid` suffices. -/
structure Compressed (V : U → Prop) : Prop where
  order_in : ∀ p q, b.le p q → V (b.atom p q)
  order_out : ∀ p q, V (b.atom p q) → b.le p q
  nat_in_p : ∀ p q, b.le (b.ap b.natGuard p) (b.ap b.natGuard q) →
    V (b.allNP (b.atom (b.dot p b.hd) (b.dot q b.hd)))
  nat_out_p : ∀ p q, V (b.allNP (b.atom (b.dot p b.hd) (b.dot q b.hd))) →
    b.le (b.ap b.natGuard p) (b.ap b.natGuard q)
  form_atom : ∀ p q, b.Form V (b.atom p q)
  form_imp : ∀ a c, b.Form V a → b.Form V c → b.Form V (b.imp a c)
  form_allNP : ∀ φ, b.Form V φ → b.Form V (b.allNP φ)
  form_sub : ∀ φ s, b.Form V φ → b.Form V (b.dot φ s)
  sub : ∀ φ s, V φ → V (b.dot φ s)
  mp : ∀ a c, V a → V (b.imp a c) → V c
  imp_trans : ∀ a c d, V (b.imp a c) → V (b.imp c d) → V (b.imp a d)
  imp_swap : ∀ a c d, V (b.imp a (b.imp c d)) → V (b.imp c (b.imp a d))
  imp_S : ∀ a c d, V (b.imp a (b.imp c d)) → V (b.imp (b.imp a c) (b.imp a d))
  imp_C : ∀ a c d, b.Form V a → b.Form V c → b.Form V d →
    V (b.imp (b.imp a (b.imp c d)) (b.imp c (b.imp a d)))
  weaken : ∀ g c, b.Form V g → V c → V (b.imp g c)
  imp_under : ∀ g a c, b.Form V g → V (b.imp a c) → V (b.imp (b.imp g a) (b.imp g c))
  gen_allNP : ∀ φ, V (b.imp (b.isNumP b.hd) φ) → V (b.allNP φ)
  ctx_gen_allNP : ∀ g φ, V (b.imp (b.dot g b.tl) (b.imp (b.isNumP b.hd) φ)) → V (b.imp g (b.allNP φ))
  allNP_inst : ∀ φ a, b.Form V φ → V (b.allNP φ) → V (b.imp (b.isNumP a) (b.dot φ (b.plug a)))
  allNP_inst_self : ∀ φ a, b.Form V φ → V (b.imp (b.allNP φ) (b.imp (b.isNumP a) (b.dot φ (b.plug a))))
  allNP_vac_imp : ∀ g c φ, b.Form V c → b.Form V φ →
    V (b.imp g (b.allNP (b.imp (b.dot c b.tl) φ))) → V (b.imp g (b.imp c (b.allNP φ)))
  nat_induct : ∀ φ, b.Form V φ → V (b.dot φ (b.plug b.zeroT)) →
    V (b.allNP (b.imp φ (b.dot φ (b.push (b.succT b.hd) b.tl)))) → V (b.allNP φ)
  ctx_induct : ∀ g φ, b.Form V φ → V (b.imp g (b.dot φ (b.plug b.zeroT))) →
    V (b.imp g (b.allNP (b.imp φ (b.dot φ (b.push (b.succT b.hd) b.tl))))) → V (b.imp g (b.allNP φ))
  atom_fst : ∀ p q, V (b.imp (b.atom p q) (b.atom (b.dot b.hd p) (b.dot b.hd q)))
  atom_snd : ∀ p q, V (b.imp (b.atom p q) (b.atom (b.dot b.tl p) (b.dot b.tl q)))
  atom_push : ∀ p q, V (b.imp (b.atom (b.dot b.hd p) (b.dot b.hd q))
    (b.imp (b.atom (b.dot b.tl p) (b.dot b.tl q))
      (b.atom (b.push (b.dot b.hd p) (b.dot b.tl p))
        (b.push (b.dot b.hd q) (b.dot b.tl q)))))
  leibniz_isNumP : ∀ a c, V (b.imp (b.eqP a c) (b.imp (b.isNumP c) (b.isNumP a)))
  numP_zero : V (b.isNumP b.zeroT)
  numP_succ : V (b.allNP (b.isNumP (b.succT b.v0)))

/-! ## Priority 5: Conservative derivability of `Compressed` from `Shallow.Basis.Closed` -/

section Conservative
variable {b} {V : U → Prop}
variable (h : b.Closed V) (hp : b.PairOrder V) (hw : b.WellFormedInv V)
include h hp hw

omit h hw in
private theorem pair_left {a c b' d : U} :
    V (b.imp (b.atom (b.push a c) (b.push b' d)) (b.atom a b')) := by
  have e := hp.atom_fst (b.push a c) (b.push b' d)
  rwa [b.hd_push, b.hd_push] at e

omit h hw in
private theorem pair_right {a c b' d : U} :
    V (b.imp (b.atom (b.push a c) (b.push b' d)) (b.atom c d)) := by
  have e := hp.atom_snd (b.push a c) (b.push b' d)
  rwa [b.tl_push, b.tl_push] at e

omit h hw in
private theorem pair_intro {a c b' d : U} :
    V (b.imp (b.atom a b') (b.imp (b.atom c d) (b.atom (b.push a c) (b.push b' d)))) := by
  have e := hp.atom_push (b.push a c) (b.push b' d)
  rwa [b.hd_push, b.hd_push, b.tl_push, b.tl_push] at e

omit hp hw in
private theorem form_eqP (a c : U) : b.Form V (b.eqP a c) := h.form_atom _ _

omit hp hw in
private theorem form_isNumP (a : U) : b.Form V (b.isNumP a) := h.form_atom _ _

omit hw in
private theorem eqP_to_eq (a c : U) : V (b.imp (b.eqP a c) (b.eq a c)) := by
  have h1 : V (b.imp (b.eqP a c) (b.atom a c)) := pair_left hp
  have h2 : V (b.imp (b.eqP a c) (b.atom c a)) := pair_right hp
  have hc := h.conj_intro (h.form_atom a c) (h.form_atom c a)
  have h3 := h.imp_trans (form_eqP h a c) (h.form_atom a c)
    (h.form_imp _ _ (h.form_atom c a) (h.form_eq a c)) h1 hc
  exact h.mp _ _ h2 (h.mp _ _ h3 (h.s_rule (form_eqP h a c) (h.form_atom c a) (h.form_eq a c)))

omit hw in
private theorem eq_to_eqP (a c : U) : V (b.imp (b.eq a c) (b.eqP a c)) := by
  have h1 := h.conj_left (h.form_atom a c) (h.form_atom c a)
  have h2 := h.conj_right (h.form_atom a c) (h.form_atom c a)
  have h3 := h.imp_trans (h.form_eq a c) (h.form_atom a c)
    (h.form_imp _ _ (h.form_atom c a) (form_eqP h a c)) h1 (pair_intro hp)
  exact h.mp _ _ h2 (h.mp _ _ h3 (h.s_rule (h.form_eq a c) (h.form_atom c a) (form_eqP h a c)))

omit hw in
private theorem isNumP_to_isNum (a : U) : V (b.imp (b.isNumP a) (b.isNum a)) := by
  have h1 : V (b.imp (b.isNumP a) (b.atom (b.dot b.natCast a) a)) := pair_left hp
  have h2 : V (b.imp (b.isNumP a) (b.eqP (b.dot b.natTest a) (b.ap b.k b.i))) := pair_right hp
  have h2' := h.imp_trans (form_isNumP h a) (form_eqP h _ _) (h.form_eq _ _) h2
    (eqP_to_eq h hp _ _)
  have hc := h.conj_intro (h.form_atom (b.dot b.natCast a) a) (h.form_eq (b.dot b.natTest a) (b.ap b.k b.i))
  have h3 := h.imp_trans (form_isNumP h a) (h.form_atom _ _)
    (h.form_imp _ _ (h.form_eq _ _) (h.form_isNum a)) h1 hc
  exact h.mp _ _ h2' (h.mp _ _ h3 (h.s_rule (form_isNumP h a) (h.form_eq _ _) (h.form_isNum a)))

omit hw in
private theorem isNum_to_isNumP (a : U) : V (b.imp (b.isNum a) (b.isNumP a)) := by
  have h1 := h.conj_left (h.form_atom (b.dot b.natCast a) a) (h.form_eq (b.dot b.natTest a) (b.ap b.k b.i))
  have h2 := h.conj_right (h.form_atom (b.dot b.natCast a) a) (h.form_eq (b.dot b.natTest a) (b.ap b.k b.i))
  have h2' := h.imp_trans (h.form_isNum a) (h.form_eq _ _) (form_eqP h _ _) h2
    (eq_to_eqP h hp _ _)
  have h3 := h.imp_trans (h.form_isNum a) (h.form_atom (b.dot b.natCast a) a)
    (h.form_imp _ _ (form_eqP h (b.dot b.natTest a) (b.ap b.k b.i)) (form_isNumP h a)) h1 (pair_intro hp)
  exact h.mp _ _ h2' (h.mp _ _ h3 (h.s_rule (h.form_isNum a) (form_eqP h _ _) (form_isNumP h a)))

omit hw in
private theorem allN_to_allNP {φ : U} (hφ : b.Form V φ) :
    V (b.imp (b.allN φ) (b.allNP φ)) := by
  have h1 := h.imp_comp (form_isNumP h b.hd) (h.form_isNum b.hd) hφ
  have h2 := h.mp _ _ (isNumP_to_isNum h hp b.hd)
    (h.mp _ _ h1 (h.imp_flip (h.form_imp _ _ (h.form_isNum b.hd) hφ)
      (h.form_imp _ _ (form_isNumP h b.hd) (h.form_isNum b.hd))
      (h.form_imp _ _ (form_isNumP h b.hd) hφ)))
  exact h.mp _ _ (h.gen _ h2)
    (h.dist_all _ _ (h.form_imp _ _ (h.form_isNum b.hd) hφ) (h.form_imp _ _ (form_isNumP h b.hd) hφ))

omit hw in
private theorem allNP_to_allN {φ : U} (hφ : b.Form V φ) :
    V (b.imp (b.allNP φ) (b.allN φ)) := by
  have h1 := h.imp_comp (h.form_isNum b.hd) (form_isNumP h b.hd) hφ
  have h2 := h.mp _ _ (isNum_to_isNumP h hp b.hd)
    (h.mp _ _ h1 (h.imp_flip (h.form_imp _ _ (form_isNumP h b.hd) hφ)
      (h.form_imp _ _ (h.form_isNum b.hd) (form_isNumP h b.hd))
      (h.form_imp _ _ (h.form_isNum b.hd) hφ)))
  exact h.mp _ _ (h.gen _ h2)
    (h.dist_all _ _ (h.form_imp _ _ (form_isNumP h b.hd) hφ) (h.form_imp _ _ (h.form_isNum b.hd) hφ))

/-- **Priority 5 (conservativity over $Z_2$):** Every rule of the compressed
positive two-level calculus `Compressed` is derivable inside
`Shallow.Basis.Closed` plus the three 2-variable pair-order laws (`PairOrder`)
and the three well-formedness inversions (`WellFormedInv`). -/
theorem Compressed.ofClosed : b.Compressed V := by
  have fl {a c : U} (hv : V (b.imp a c)) : b.Form V a :=
    hw.form_imp_left a c (hw.form_of_valid _ hv)
  have fr {a c : U} (hv : V (b.imp a c)) : b.Form V c :=
    hw.form_imp_right a c (hw.form_of_valid _ hv)
  refine
    { order_in := h.order_in
      order_out := h.order_out
      nat_in_p := fun p q hle =>
        h.mp _ _ (h.nat_in p q hle) (allN_to_allNP h hp (h.form_atom _ _))
      nat_out_p := fun p q hv =>
        h.nat_out p q (h.mp _ _ hv (allNP_to_allN h hp (h.form_atom _ _)))
      form_atom := h.form_atom
      form_imp := h.form_imp
      form_allNP := fun φ hφ => h.form_all _ (h.form_imp _ _ (form_isNumP h b.hd) hφ)
      form_sub := fun φ s hφ => h.form_sub hφ s
      sub := h.sub
      mp := h.mp
      imp_trans := fun a c d h1 h2 =>
        h.imp_trans (fl h1) (fr h1) (fr h2) h1 h2
      imp_swap := fun a c d h1 =>
        h.mp _ _ h1 (h.imp_flip (fl h1)
          (hw.form_imp_left _ _ (fr h1))
          (hw.form_imp_right _ _ (fr h1)))
      imp_S := fun a c d h1 =>
        h.mp _ _ h1 (h.s_rule (fl h1)
          (hw.form_imp_left _ _ (fr h1))
          (hw.form_imp_right _ _ (fr h1)))
      imp_C := fun a c d ha hc hd => h.imp_flip ha hc hd
      weaken := fun g c hg hc => h.mp _ _ hc (h.k_ax c g (hw.form_of_valid _ hc) hg)
      imp_under := fun g a c hg h1 =>
        h.mp _ _ h1 (h.imp_comp hg (fl h1) (fr h1))
      gen_allNP := fun φ h1 => h.gen _ h1
      ctx_gen_allNP := fun g φ h1 => ?_
      allNP_inst := fun φ a hφ h1 => ?_
      allNP_inst_self := fun φ a hφ => ?_
      allNP_vac_imp := fun g c φ hc hφ h1 => ?_
      nat_induct := fun φ hφ h0 hs => ?_
      ctx_induct := fun g φ hφ h0 hs => ?_
      atom_fst := hp.atom_fst
      atom_snd := hp.atom_snd
      atom_push := hp.atom_push
      leibniz_isNumP := fun a c => ?_
      numP_zero := h.mp _ _ h.num_zero (isNum_to_isNumP h hp b.zeroT)
      numP_succ := h.mp _ _ ?_ (allN_to_allNP h hp (form_isNumP h _)) }
  -- ctx_gen_allNP
  · have hg' := fl h1
    have hφ := hw.form_imp_right _ _ (fr h1)
    have hg : b.Form V g := by
      have e := h.sub _ (b.push b.i b.i) hg'
      rw [b.imp_dot, b.assoc, b.tl_push, b.right] at e
      exact e
    have h2 := h.mp _ _ (h.gen _ h1)
      (h.dist_all _ _ hg' (h.form_imp _ _ (form_isNumP h b.hd) hφ))
    exact h.imp_trans hg (h.form_all _ hg') (h.form_all _ (h.form_imp _ _ (form_isNumP h b.hd) hφ))
      (h.vac g hg) h2
  -- allNP_inst
  · have h2 := h.mp _ _ h1 (h.inst _ a (h.form_imp _ _ (form_isNumP h b.hd) hφ))
    rwa [b.imp_dot, b.isNumP_dot, Basis.plug, b.hd_push] at h2
  -- allNP_inst_self
  · have hi := h.inst (b.imp (b.isNumP b.hd) φ) a (h.form_imp _ _ (form_isNumP h b.hd) hφ)
    rwa [b.imp_dot, b.isNumP_dot, Basis.plug, b.hd_push] at hi
  -- allNP_vac_imp
  · have hg := fl h1
    have hc' := h.form_sub hc b.tl
    have hfl := h.imp_flip (form_isNumP h b.hd) hc' hφ
    have hflAll := h.mp _ _ (h.gen _ hfl)
      (h.dist_all _ _ (h.form_imp _ _ (form_isNumP h b.hd) (h.form_imp _ _ hc' hφ))
        (h.form_imp _ _ hc' (h.form_imp _ _ (form_isNumP h b.hd) hφ)))
    have hdist := h.dist_all _ _ hc' (h.form_imp _ _ (form_isNumP h b.hd) hφ)
    have hstep1 := h.imp_trans (h.form_all _ (h.form_imp _ _ (form_isNumP h b.hd) (h.form_imp _ _ hc' hφ)))
      (h.form_all _ (h.form_imp _ _ hc' (h.form_imp _ _ (form_isNumP h b.hd) hφ)))
      (h.form_imp _ _ (h.form_all _ hc') (h.form_all _ (h.form_imp _ _ (form_isNumP h b.hd) hφ)))
      hflAll hdist
    have hcomp := h.imp_comp hc (h.form_all _ hc') (h.form_all _ (h.form_imp _ _ (form_isNumP h b.hd) hφ))
    have hstep2 := h.mp _ _ (h.vac c hc)
      (h.mp _ _ hcomp (h.imp_flip
        (h.form_imp _ _ (h.form_all _ hc') (h.form_all _ (h.form_imp _ _ (form_isNumP h b.hd) hφ)))
        (h.form_imp _ _ hc (h.form_all _ hc'))
        (h.form_imp _ _ hc (h.form_all _ (h.form_imp _ _ (form_isNumP h b.hd) hφ)))))
    have hstep := h.imp_trans (h.form_all _ (h.form_imp _ _ (form_isNumP h b.hd) (h.form_imp _ _ hc' hφ)))
      (h.form_imp _ _ (h.form_all _ hc') (h.form_all _ (h.form_imp _ _ (form_isNumP h b.hd) hφ)))
      (h.form_imp _ _ hc (h.form_all _ (h.form_imp _ _ (form_isNumP h b.hd) hφ)))
      hstep1 hstep2
    exact h.imp_trans hg (h.form_all _ (h.form_imp _ _ (form_isNumP h b.hd) (h.form_imp _ _ hc' hφ)))
      (h.form_imp _ _ hc (h.form_all _ (h.form_imp _ _ (form_isNumP h b.hd) hφ))) h1 hstep
  -- nat_induct
  · have hs' := h.mp _ _ hs (allNP_to_allN h hp (h.form_imp _ _ hφ (h.form_sub hφ _)))
    exact h.mp _ _ (formula_induct h hφ h0 hs') (allN_to_allNP h hp hφ)
  -- ctx_induct
  · have hg := fl hs
    have hs' := h.imp_trans hg
      (h.form_all _ (h.form_imp _ _ (form_isNumP h b.hd) (h.form_imp _ _ hφ (h.form_sub hφ _))))
      (h.form_allN (h.form_imp _ _ hφ (h.form_sub hφ _))) hs
      (allNP_to_allN h hp (h.form_imp _ _ hφ (h.form_sub hφ _)))
    have hres := formula_induct_ctx h hg hφ h0 hs'
    exact h.imp_trans hg (h.form_allN hφ) (h.form_all _ (h.form_imp _ _ (form_isNumP h b.hd) hφ))
      hres (allN_to_allNP h hp hφ)
  -- leibniz_isNumP
  · have he1 : V (b.imp (b.eqP a c) (b.eq c a)) := by
      have h1 : V (b.imp (b.eqP a c) (b.atom c a)) := pair_right hp
      have h2 : V (b.imp (b.eqP a c) (b.atom a c)) := pair_left hp
      have hc := h.conj_intro (h.form_atom c a) (h.form_atom a c)
      have h3 := h.imp_trans (form_eqP h a c) (h.form_atom c a)
        (h.form_imp _ _ (h.form_atom a c) (h.form_eq c a)) h1 hc
      exact h.mp _ _ h2 (h.mp _ _ h3 (h.s_rule (form_eqP h a c) (h.form_atom a c) (h.form_eq c a)))
    have hl := h.leibniz_rule (φ := b.isNumP b.hd) (a := c) (x := a) (form_isNumP h b.hd)
    simp only [b.isNumP_dot, Basis.plug, b.hd_push] at hl
    exact h.imp_trans (form_eqP h a c) (h.form_eq c a)
      (h.form_imp _ _ (form_isNumP h c) (form_isNumP h a)) he1 hl
  -- numP_succ
  · have h1 := h.mp _ _ (isNum_to_isNumP h hp (b.succT b.v0))
      (h.imp_comp (h.form_isNum b.hd) (h.form_isNum _) (form_isNumP h _))
    exact h.mp _ _ h.num_succ (h.mp _ _ (h.gen _ h1)
      (h.dist_all _ _ (h.form_imp _ _ (h.form_isNum b.hd) (h.form_isNum _))
        (h.form_imp _ _ (h.form_isNum b.hd) (form_isNumP h _))))

end Conservative
end Basis

/-! ## Priority 1 & 2 Concrete Semantics in `Completion` -/

section ConcreteSemantics

local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)
local notation "DIV" => embed Behavior.div

/-- Pair-order conjunction in `Completion`: `⟨a, c⟩ ≤ ⟨b, d⟩ ↔ a ≤ b ∧ c ≤ d`. -/
theorem pair_le_iff (a b c d : Completion) : pair a c ≤ pair b d ↔ a ≤ b ∧ c ≤ d := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h1 := app_mono (le_refl concrete.hd) h
      rwa [hd_pair, hd_pair] at h1
    · have h2 := app_mono (le_refl concrete.tl) h
      rwa [tl_pair, tl_pair] at h2
  · rintro ⟨hab, hcd⟩
    exact app_mono (app_mono (le_refl _) hab) hcd

/-- Pointwise pair-order conjunction on open terms:
`[a, c] ≤ [b, d] ↔ a ≤ b ∧ c ≤ d`. -/
theorem push_le_iff (a b c d : Completion) :
    concrete.push a c ≤ concrete.push b d ↔ a ≤ b ∧ c ≤ d := by
  constructor
  · intro h
    refine ⟨le_of_app_le fun e => ?_, le_of_app_le fun e => ?_⟩
    · have he := app_mono h (le_refl e)
      rw [push_at, push_at, pair_le_iff] at he
      exact he.1
    · have he := app_mono h (le_refl e)
      rw [push_at, push_at, pair_le_iff] at he
      exact he.2
  · rintro ⟨hab, hcd⟩
    refine le_of_app_le fun e => ?_
    rw [push_at, push_at, pair_le_iff]
    exact ⟨app_mono hab le_rfl, app_mono hcd le_rfl⟩

/-- Atomic pair-order conjunction bridges directly to `Valid`. -/
theorem valid_atom_push (a b c d : Completion) :
    Valid (concrete.atom (concrete.push a c) (concrete.push b d)) ↔ a ≤ b ∧ c ≤ d := by
  rw [← push_le_iff]
  exact ⟨checked.order_out _ _, checked.order_in _ _⟩

/-- Single-atom `eqP` decodes directly to pointwise equality. -/
theorem decodes_eqP (a c e : Completion) :
    Decodes (app (concrete.eqP a c) e) (app a e = app c e) := by
  have he : (pair (app a e) (app c e) ≤ pair (app c e) (app a e)) = (app a e = app c e) := by
    apply propext
    rw [pair_le_iff]
    exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => ⟨h.le, h.ge⟩⟩
  rw [← he, Basis.eqP, atom_at, push_at, push_at]
  exact .atom _ _

/-- Single-atom `isNumP` decodes directly to `Cut.number`. -/
theorem decodes_isNumP (a e : Completion) :
    Decodes (app (concrete.isNumP a) e) (Cut.number (app a e)) := by
  have hcast_ext : app a e ≤ app (embed DiscreteTestable.nat.cast) (app a e) := by
    have hle : embed (Algebra.denote Term.identity) ≤ embed DiscreteTestable.nat.cast := by
      rw [embed_le_iff]
      exact Behavior.le_of_app_le fun x => by
        rw [Plotkin.id_app]
        exact DiscreteTestable.nat.isClosure.extensive x
    simpa only [identity_apply] using app_mono hle (le_refl (app a e))
  have he : (pair (app (embed DiscreteTestable.nat.cast) (app a e))
      (pair (app (embed DiscreteTestable.nat.test) (app a e)) I) ≤
      pair (app a e) (pair I (app (embed DiscreteTestable.nat.test) (app a e)))) =
      Cut.number (app a e) := by
    apply propext
    rw [pair_le_iff, pair_le_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨le_antisymm h1 hcast_ext, le_antisymm h2 h3⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1.le, h2.le, h2.ge⟩
  rw [← he, Basis.isNumP, atom_at, push_at, push_at, push_at, push_at]
  change Decodes (app K (pair
    (pair (app (comp (embed DiscreteTestable.nat.cast) a) e)
      (pair (app (comp (embed DiscreteTestable.nat.test) a) e) (app (app K I) e)))
    (pair (app a e)
      (pair (app (app K I) e) (app (comp (embed DiscreteTestable.nat.test) a) e))))) _
  simp only [comp_apply, k_apply]
  exact .atom _ _

/-- Single-atom `allNP` decodes to universal quantification over Scott numerals. -/
theorem decodes_allNP {φ e : Completion} {P : Completion → Prop}
    (h : ∀ x, Decodes (app φ (pair x e)) (P x)) :
    Decodes (app (concrete.allNP φ) e) (∀ n : ℕ, P (embed (PartrecCompiler.num n))) := by
  have he : (∀ x, Cut.number x → P x) = (∀ n : ℕ, P (embed (PartrecCompiler.num n))) := by
    apply propext
    constructor
    · intro hx n
      exact hx _ ((Cut.number_iff _).mpr ⟨n, rfl⟩)
    · intro hn x hx
      obtain ⟨n, rfl⟩ := (Cut.number_iff _).mp hx
      exact hn n
  rw [← he, Basis.allNP, all_at]
  refine .all fun x => ?_
  rw [Cut.OpenModel.body_at, imp_at]
  have hn := decodes_isNumP concrete.hd (pair x e)
  rw [hd_pair] at hn
  exact .imp hn (h x)

/-- Single-atom `eqP` is valid iff the two combinators are equal. -/
theorem valid_eqP_iff (a c : Completion) : Valid (concrete.eqP a c) ↔ a = c := by
  constructor
  · intro hv
    apply ext_app
    intro e
    obtain ⟨P, hP, hp⟩ := hv e
    exact (Decodes.unique (decodes_eqP a c e) hP) ▸ hp
  · rintro rfl e
    exact ⟨_, decodes_eqP a a e, rfl⟩

/-- Native `JOIN` conjunction for zero-kernel memberships. -/
theorem valid_mem_and (a x c y : Completion) :
    Valid (concrete.mem a x) ∧ Valid (concrete.mem c y) ↔
      (app (app S x) a) ⊔ (app (app S y) c) ≤ app K BOT := by
  have h1 : Valid (concrete.mem a x) ↔ app (app S x) a ≤ app K BOT :=
    ⟨checked.order_out _ _, checked.order_in _ _⟩
  have h2 : Valid (concrete.mem c y) ↔ app (app S y) c ≤ app K BOT :=
    ⟨checked.order_out _ _, checked.order_in _ _⟩
  rw [h1, h2]
  exact ⟨fun ⟨ha, hb⟩ => sup_le ha hb, fun h => ⟨le_sup_left.trans h, le_sup_right.trans h⟩⟩

/-- Native `LESS` + `COMP` implication for zero-kernel memberships (zero `imp` constructor). -/
theorem valid_mem_imp (a x c y : Completion) :
    Valid (concrete.imp (concrete.mem a x) (concrete.mem c y)) ↔
      app (app S y) c ≤ comp DIV (app (app S x) a) := by
  rw [Kernel.consequence]
  have hd_mem (e : Completion) :
      Decodes (app (concrete.imp (concrete.mem a x) (concrete.mem c y)) e)
        (app (app (app S x) a) e ≤ BOT → app (app (app S y) c) e ≤ BOT) := by
    rw [imp_at, Basis.mem, Basis.mem, atom_at, atom_at]
    change Decodes (pair (app K (pair (app (app (app S x) a) e) (app (app K BOT) e)))
      (app K (pair (app (app (app S y) c) e) (app (app K BOT) e)))) _
    rw [k_apply]
    exact .imp (.atom _ _) (.atom _ _)
  constructor
  · intro hv e hxe
    obtain ⟨P, hP, hp⟩ := hv e
    have himp := (Decodes.unique (hd_mem e) hP) ▸ hp
    exact le_antisymm (himp hxe.le) (embed_bot_le _)
  · intro h e
    exact ⟨_, hd_mem e, fun hx => (h e (le_antisymm hx (embed_bot_le _))).le⟩

/-- Native `LESS` + `COMP` + `JOIN` implication with two kernel premises. -/
theorem valid_mem_imp2 (a x b y c z : Completion) :
    Valid (concrete.imp (concrete.mem a x) (concrete.imp (concrete.mem b y) (concrete.mem c z))) ↔
      app (app S z) c ≤ comp DIV ((app (app S x) a) ⊔ (app (app S y) b)) := by
  rw [Kernel.discharge]
  have hd_mem2 (e : Completion) :
      Decodes (app (concrete.imp (concrete.mem a x)
        (concrete.imp (concrete.mem b y) (concrete.mem c z))) e)
        (app (app (app S x) a) e ≤ BOT → app (app (app S y) b) e ≤ BOT →
          app (app (app S z) c) e ≤ BOT) := by
    rw [imp_at, imp_at, Basis.mem, Basis.mem, Basis.mem, atom_at, atom_at, atom_at]
    change Decodes (pair (app K (pair (app (app (app S x) a) e) (app (app K BOT) e)))
      (pair (app K (pair (app (app (app S y) b) e) (app (app K BOT) e)))
        (app K (pair (app (app (app S z) c) e) (app (app K BOT) e))))) _
    rw [k_apply]
    exact .imp (.atom _ _) (.imp (.atom _ _) (.atom _ _))
  constructor
  · intro hv e hxe hye
    obtain ⟨P, hP, hp⟩ := hv e
    have himp := (Decodes.unique (hd_mem2 e) hP) ▸ hp
    exact le_antisymm (himp hxe.le hye.le) (embed_bot_le _)
  · intro h e
    exact ⟨_, hd_mem2 e, fun hx hy =>
      (h e (le_antisymm hx (embed_bot_le _)) (le_antisymm hy (embed_bot_le _))).le⟩

/-- Soundness of `PairOrder` in `Completion`. -/
theorem pairOrder_checked : concrete.PairOrder Valid := by
  constructor
  · intro p q e
    refine ⟨app p e ≤ app q e → app concrete.hd (app p e) ≤ app concrete.hd (app q e), ?_,
      fun h => app_mono le_rfl h⟩
    rw [imp_at, atom_at, atom_at]
    change Decodes (pair (app K (pair (app p e) (app q e)))
      (app K (pair (app (comp concrete.hd p) e) (app (comp concrete.hd q) e)))) _
    rw [comp_apply, comp_apply]
    exact .imp (.atom _ _) (.atom _ _)
  · intro p q e
    refine ⟨app p e ≤ app q e → app concrete.tl (app p e) ≤ app concrete.tl (app q e), ?_,
      fun h => app_mono le_rfl h⟩
    rw [imp_at, atom_at, atom_at]
    change Decodes (pair (app K (pair (app p e) (app q e)))
      (app K (pair (app (comp concrete.tl p) e) (app (comp concrete.tl q) e)))) _
    rw [comp_apply, comp_apply]
    exact .imp (.atom _ _) (.atom _ _)
  · intro p q e
    refine ⟨app concrete.hd (app p e) ≤ app concrete.hd (app q e) →
        app concrete.tl (app p e) ≤ app concrete.tl (app q e) →
        pair (app concrete.hd (app p e)) (app concrete.tl (app p e)) ≤
        pair (app concrete.hd (app q e)) (app concrete.tl (app q e)), ?_,
      fun h1 h2 => (pair_le_iff _ _ _ _).mpr ⟨h1, h2⟩⟩
    rw [imp_at, imp_at, atom_at, atom_at, atom_at, push_at, push_at]
    change Decodes (pair (app K (pair (app (comp concrete.hd p) e) (app (comp concrete.hd q) e)))
      (pair (app K (pair (app (comp concrete.tl p) e) (app (comp concrete.tl q) e)))
        (app K (pair (pair (app (comp concrete.hd p) e) (app (comp concrete.tl p) e))
          (pair (app (comp concrete.hd q) e) (app (comp concrete.tl q) e)))))) _
    simp only [comp_apply]
    exact .imp (.atom _ _) (.imp (.atom _ _) (.atom _ _))

/-- Soundness of `WellFormedInv` in `Completion`. -/
theorem wellFormedInv_checked : concrete.WellFormedInv Valid := by
  constructor
  · intro φ hv
    rw [form_iff]
    intro e
    obtain ⟨P, hP, _⟩ := hv e
    exact ⟨P, hP⟩
  · intro a c hf
    rw [form_iff] at hf ⊢
    intro e
    obtain ⟨R, hR⟩ := hf e
    rw [imp_at] at hR
    generalize he : pair (app a e) (app c e) = z at hR
    cases hR with
    | imp hP _ =>
      obtain ⟨rfl, _⟩ := Cut.OpenModel.pair_eq.mp he
      exact ⟨_, hP⟩
    | atom _ _ => exact (Cut.Sections.const_ne_pair _ _ _ he.symm).elim
    | all _ => exact (Cut.Sections.const_ne_pair _ _ _ he.symm).elim
  · intro a c hf
    rw [form_iff] at hf ⊢
    intro e
    obtain ⟨R, hR⟩ := hf e
    rw [imp_at] at hR
    generalize he : pair (app a e) (app c e) = z at hR
    cases hR with
    | imp _ hQ =>
      obtain ⟨_, rfl⟩ := Cut.OpenModel.pair_eq.mp he
      exact ⟨_, hQ⟩
    | atom _ _ => exact (Cut.Sections.const_ne_pair _ _ _ he.symm).elim
    | all _ => exact (Cut.Sections.const_ne_pair _ _ _ he.symm).elim

end ConcreteSemantics

/-! ## Priority 3: Compressed positive Ackermann proof & direct `natGuard` export -/

/-- Three 1-step operational Ackermann equations using single-atom `eqP` and `isNumP`. -/
structure AckOpP {U : Type} (b : Basis U) (V : U → Prop) (ack : U) : Prop where
  ax1 : V (b.allNP (b.eqP (ackApp b ack b.zeroT b.v0) (b.succT b.v0)))
  ax2 : V (b.allNP (b.eqP (ackApp b ack (b.succT b.v0) b.zeroT)
    (ackApp b ack b.v0 (b.succT b.zeroT))))
  ax3 : V (b.allNP (b.allNP (b.imp (b.isNumP (ackApp b ack (b.succT b.v1) b.v0))
    (b.eqP (ackApp b ack (b.succT b.v1) (b.succT b.v0))
      (ackApp b ack b.v1 (ackApp b ack (b.succT b.v1) b.v0))))))

section CompressedAckermann
variable {U : Type} {b : Basis U} {V : U → Prop} (h : b.Compressed V)
include h

omit h in
private theorem ackApp_dot' (ack a c s : U) :
    b.dot (ackApp b ack a c) s = ackApp b ack (b.dot a s) (b.dot c s) := by
  simp only [ackApp, b.assoc, b.push_dot]

private theorem ctx_mp_p {g a c : U} (df : V (b.imp g (b.imp a c))) (da : V (b.imp g a)) :
    V (b.imp g c) :=
  h.mp _ _ da (h.imp_S _ _ _ df)

private theorem form_eqP_c (a c : U) : b.Form V (b.eqP a c) := h.form_atom _ _
private theorem form_isNumP_c (a : U) : b.Form V (b.isNumP a) := h.form_atom _ _

/-- **Priority 3 (compressed positive Ackermann totality):** Derived purely
inside `Basis.Compressed` using only `atom`, `imp`, and `allNP` (zero `neg`,
`fls`, `conj`, `comprehension`, `k_ax`, `s_ax`, or `dne`). -/
theorem ack_total_p {ack : U} (ha : AckOpP b V ack) :
    V (b.allNP (b.allNP (b.isNumP (ackApp b ack b.v1 b.v0)))) := by
  let outer := b.allNP (b.isNumP (ackApp b ack b.v1 b.v0))
  have houter : b.Form V outer := h.form_allNP _ (form_isNumP_c h _)
  refine h.nat_induct outer houter ?_ ?_
  -- Base case (m = 0): `∀N n. isNumP (ack 0 n)` in 5 positive steps
  · have hrew : b.dot outer (b.plug b.zeroT) = b.allNP (b.isNumP (ackApp b ack b.zeroT b.v0)) := by
      simp only [outer, b.allNP_dot, b.isNumP_dot, ackApp_dot', Basis.v0, Basis.v1,
        Basis.lift, Basis.plug, b.hd_push, b.assoc, b.tl_push]
      rw [← b.assoc, b.hd_push, b.zeroT_dot]
    rw [hrew]
    apply h.gen_allNP
    have h1 : V (b.imp (b.isNumP b.hd) (b.eqP (ackApp b ack b.zeroT b.v0) (b.succT b.v0))) := by
      have e := h.allNP_inst _ b.hd (form_eqP_c h _ _) ha.ax1
      simpa only [b.eqP_dot, ackApp_dot', b.zeroT_dot, b.succT_dot, Basis.v0, Basis.plug, b.hd_push] using e
    have h2 : V (b.imp (b.isNumP b.hd) (b.isNumP (b.succT b.v0))) := by
      have e := h.allNP_inst _ b.hd (form_isNumP_c h _) h.numP_succ
      simpa only [b.isNumP_dot, b.succT_dot, Basis.v0, Basis.plug, b.hd_push] using e
    exact ctx_mp_p h (h.imp_trans _ _ _ h1 (h.leibniz_isNumP _ _)) h2
  -- Step case (m → m+1): inner `ctx_induct` with `g := outer` and `inner := isNumP v1 → isNumP (ack (S v1) v0)`
  · have hrew : b.dot outer (b.push (b.succT b.hd) b.tl) =
        b.allNP (b.isNumP (ackApp b ack (b.succT b.v1) b.v0)) := by
      simp only [outer, b.allNP_dot, b.isNumP_dot, ackApp_dot', Basis.v0, Basis.v1,
        Basis.lift, b.hd_push, b.assoc, b.tl_push]
      rw [← b.assoc, b.hd_push, b.succT_dot]
    rw [hrew]
    apply h.gen_allNP
    let inner := b.imp (b.isNumP b.v1) (b.isNumP (ackApp b ack (b.succT b.v1) b.v0))
    have hinner : b.Form V inner := h.form_imp _ _ (form_isNumP_c h _) (form_isNumP_c h _)
    have hInd : V (b.imp outer (b.allNP inner)) := by
      refine h.ctx_induct outer inner hinner ?_ ?_
      -- Inner base (n = 0): `outer → isNumP m → isNumP (ack (S m) 0)`
      · have hrew0 : b.dot inner (b.plug b.zeroT) =
            b.imp (b.isNumP b.v0) (b.isNumP (ackApp b ack (b.succT b.v0) b.zeroT)) := by
          simp only [inner, b.imp_dot, b.isNumP_dot, ackApp_dot', b.succT_dot,
            Basis.v0, Basis.v1, Basis.plug, b.hd_push, b.assoc, b.tl_push, b.right]
        rw [hrew0]
        have h1 : V (b.isNumP (b.succT b.zeroT)) := by
          have e := h.mp _ _ h.numP_zero (h.allNP_inst _ b.zeroT (form_isNumP_c h _) h.numP_succ)
          simpa only [b.isNumP_dot, b.succT_dot, Basis.v0, Basis.plug, b.hd_push] using e
        have h_ih1 : V (b.imp outer (b.isNumP (ackApp b ack b.v0 (b.succT b.zeroT)))) := by
          have e := h.allNP_inst_self (b.isNumP (ackApp b ack b.v1 b.v0)) (b.succT b.zeroT)
            (form_isNumP_c h _)
          have e2 := h.mp _ _ h1 (h.imp_swap _ _ _ e)
          simpa only [outer, b.isNumP_dot, ackApp_dot', Basis.v0, Basis.v1, Basis.plug,
            b.hd_push, b.assoc, b.tl_push, b.right] using e2
        have h_ax2 : V (b.imp (b.isNumP b.v0)
            (b.eqP (ackApp b ack (b.succT b.v0) b.zeroT) (ackApp b ack b.v0 (b.succT b.zeroT)))) := by
          have e := h.allNP_inst _ b.v0 (form_eqP_c h _ _) ha.ax2
          simpa only [b.eqP_dot, ackApp_dot', b.succT_dot, b.zeroT_dot, Basis.v0, Basis.plug, b.hd_push] using e
        have h_lb := h.imp_trans _ _ _ h_ax2 (h.leibniz_isNumP _ _)
        exact h.imp_trans _ _ _ h_ih1 (h.imp_swap _ _ _ h_lb)
      -- Inner step (n → n+1): `outer → ∀N n. inner → inner[S n]`
      · have hrews : b.dot inner (b.push (b.succT b.hd) b.tl) =
            b.imp (b.isNumP b.v1) (b.isNumP (ackApp b ack (b.succT b.v1) (b.succT b.v0))) := by
          simp only [inner, b.imp_dot, b.isNumP_dot, ackApp_dot', b.succT_dot,
            Basis.v0, Basis.v1, b.hd_push, b.assoc, b.tl_push]
        rw [hrews]
        apply h.ctx_gen_allNP
        let A := ackApp b ack (b.succT b.v1) b.v0
        let B := ackApp b ack (b.succT b.v1) (b.succT b.v0)
        let C := ackApp b ack b.v1 A
        -- 1. `outer[tl] → isNumP A → isNumP C`
        have h_outer : V (b.imp (b.dot outer b.tl) (b.imp (b.isNumP A) (b.isNumP C))) := by
          have e := h.allNP_inst_self
            (b.dot (b.isNumP (ackApp b ack b.v1 b.v0)) (b.lift b.tl)) A
            (h.form_sub _ _ (form_isNumP_c h _))
          have hrew1 : b.allNP (b.dot (b.isNumP (ackApp b ack b.v1 b.v0)) (b.lift b.tl)) =
              b.dot outer b.tl := (b.allNP_dot _ _).symm
          rw [hrew1] at e
          simpa only [A, C, b.isNumP_dot, ackApp_dot', Basis.v0, Basis.v1,
            Basis.lift, Basis.plug, b.hd_push, b.assoc, b.tl_push, b.right] using e
        -- 2. `isNumP v1 → isNumP v0 → isNumP A → eqP B C`
        have h_ax3 : V (b.imp (b.isNumP b.v1) (b.imp (b.isNumP b.v0) (b.imp (b.isNumP A) (b.eqP B C)))) := by
          have e1 := h.allNP_inst _ b.v1
            (h.form_allNP _ (h.form_imp _ _ (form_isNumP_c h _) (form_eqP_c h _ _))) ha.ax3
          rw [b.allNP_dot] at e1
          have e2 := h.allNP_inst_self
            (b.dot (b.imp (b.isNumP (ackApp b ack (b.succT b.v1) b.v0))
              (b.eqP (ackApp b ack (b.succT b.v1) (b.succT b.v0))
                (ackApp b ack b.v1 (ackApp b ack (b.succT b.v1) b.v0)))) (b.lift (b.plug b.v1)))
            b.v0
            (h.form_sub _ _ (h.form_imp _ _ (form_isNumP_c h _) (form_eqP_c h _ _)))
          have e3 := h.imp_trans _ _ _ e1 e2
          simpa only [A, B, C, b.imp_dot, b.isNumP_dot, b.eqP_dot, ackApp_dot', b.succT_dot,
            Basis.v0, Basis.v1, Basis.lift, Basis.plug, b.hd_push, b.assoc, b.tl_push, b.right] using e3
        -- 3. Pack atomic conjunction `M := isNumP v1 ∧ isNumP v0` and `N := M ∧ isNumP A`
        let p1 := b.push (b.dot b.natCast b.v1) (b.push (b.dot b.natTest b.v1) (b.ap b.k b.i))
        let q1 := b.push b.v1 (b.push (b.ap b.k b.i) (b.dot b.natTest b.v1))
        let p0 := b.push (b.dot b.natCast b.v0) (b.push (b.dot b.natTest b.v0) (b.ap b.k b.i))
        let q0 := b.push b.v0 (b.push (b.ap b.k b.i) (b.dot b.natTest b.v0))
        let pA := b.push (b.dot b.natCast A) (b.push (b.dot b.natTest A) (b.ap b.k b.i))
        let qA := b.push A (b.push (b.ap b.k b.i) (b.dot b.natTest A))
        let M := b.atom (b.push p1 p0) (b.push q1 q0)
        let N := b.atom (b.push (b.push p1 p0) pA) (b.push (b.push q1 q0) qA)
        have hM1 : V (b.imp M (b.isNumP b.v1)) := by
          have e := h.atom_fst (b.push p1 p0) (b.push q1 q0)
          rwa [b.hd_push, b.hd_push] at e
        have hM0 : V (b.imp M (b.isNumP b.v0)) := by
          have e := h.atom_snd (b.push p1 p0) (b.push q1 q0)
          rwa [b.tl_push, b.tl_push] at e
        have hM_intro : V (b.imp (b.isNumP b.v1) (b.imp (b.isNumP b.v0) M)) := by
          have e := h.atom_push (b.push p1 p0) (b.push q1 q0)
          rwa [b.hd_push, b.hd_push, b.tl_push, b.tl_push] at e
        have hN_M : V (b.imp N M) := by
          have e := h.atom_fst (b.push (b.push p1 p0) pA) (b.push (b.push q1 q0) qA)
          rwa [b.hd_push, b.hd_push] at e
        have hN_A : V (b.imp N (b.isNumP A)) := by
          have e := h.atom_snd (b.push (b.push p1 p0) pA) (b.push (b.push q1 q0) qA)
          rwa [b.tl_push, b.tl_push] at e
        have hN_intro : V (b.imp M (b.imp (b.isNumP A) N)) := by
          have e := h.atom_push (b.push (b.push p1 p0) pA) (b.push (b.push q1 q0) qA)
          rwa [b.hd_push, b.hd_push, b.tl_push, b.tl_push] at e
        -- 4. Combine `N → isNumP C → isNumP B` with `outer[tl] → N → isNumP C` to get `N → outer[tl] → isNumP B`:
        have hM_eq : V (b.imp M (b.imp (b.isNumP A) (b.eqP B C))) :=
          ctx_mp_p h (h.imp_trans _ _ _ hM1 h_ax3) hM0
        have hN_lb : V (b.imp N (b.imp (b.isNumP C) (b.isNumP B))) :=
          h.imp_trans _ _ _ (ctx_mp_p h (h.imp_trans _ _ _ hN_M hM_eq) hN_A) (h.leibniz_isNumP B C)
        have hN_C : V (b.imp N (b.imp (b.dot outer b.tl) (b.isNumP C))) :=
          h.imp_trans _ _ _ hN_A (h.imp_swap _ _ _ h_outer)
        have hN_B : V (b.imp N (b.imp (b.dot outer b.tl) (b.isNumP B))) :=
          h.imp_swap _ _ _ (h.imp_trans _ _ _ (h.imp_swap _ _ _ hN_C) (h.imp_S _ _ _ hN_lb))
        -- 5. Unpack `N` → `M` → `isNumP v1, isNumP v0`, apply `imp_S` to plug `inner = isNumP v1 → isNumP A`:
        have hMA : V (b.imp M (b.imp (b.isNumP A) (b.imp (b.dot outer b.tl) (b.isNumP B)))) :=
          h.imp_trans _ _ _ hN_intro (h.imp_under _ _ _ (form_isNumP_c h _) hN_B)
        have h10A : V (b.imp (b.isNumP b.v1)
            (b.imp (b.isNumP b.v0) (b.imp (b.isNumP A) (b.imp (b.dot outer b.tl) (b.isNumP B))))) :=
          h.imp_trans _ _ _ hM_intro (h.imp_under _ _ _ (form_isNumP_c h _) hMA)
        have h1A0 : V (b.imp (b.isNumP b.v1)
            (b.imp (b.isNumP A) (b.imp (b.isNumP b.v0) (b.imp (b.dot outer b.tl) (b.isNumP B))))) :=
          h.imp_trans _ _ _ h10A (h.imp_C _ _ _ (form_isNumP_c h _) (form_isNumP_c h _)
            (h.form_imp _ _ (h.form_sub _ _ houter) (form_isNumP_c h _)))
        have h_in10o : V (b.imp inner
            (b.imp (b.isNumP b.v1) (b.imp (b.isNumP b.v0) (b.imp (b.dot outer b.tl) (b.isNumP B))))) :=
          h.imp_S _ _ _ h1A0
        have h_in01o : V (b.imp inner
            (b.imp (b.isNumP b.v0) (b.imp (b.isNumP b.v1) (b.imp (b.dot outer b.tl) (b.isNumP B))))) :=
          h.imp_trans _ _ _ h_in10o (h.imp_C _ _ _ (form_isNumP_c h _) (form_isNumP_c h _)
            (h.form_imp _ _ (h.form_sub _ _ houter) (form_isNumP_c h _)))
        have h_in0o1 : V (b.imp inner
            (b.imp (b.isNumP b.v0) (b.imp (b.dot outer b.tl) (b.imp (b.isNumP b.v1) (b.isNumP B))))) :=
          h.imp_trans _ _ _ h_in01o (h.imp_under _ _ _ (form_isNumP_c h _)
            (h.imp_C _ _ _ (form_isNumP_c h _) (h.form_sub _ _ houter) (form_isNumP_c h _)))
        have h_0ino1 := h.imp_swap _ _ _ h_in0o1
        have h_0oin1 : V (b.imp (b.isNumP b.v0)
            (b.imp (b.dot outer b.tl) (b.imp inner (b.imp (b.isNumP b.v1) (b.isNumP B))))) :=
          h.imp_trans _ _ _ h_0ino1 (h.imp_C _ _ _ hinner (h.form_sub _ _ houter)
            (h.form_imp _ _ (form_isNumP_c h _) (form_isNumP_c h _)))
        exact h.imp_swap _ _ _ h_0oin1
    -- Finally swap `isNumP v1` out of `outer → ∀N n. (isNumP v1 → isNumP (ack (S v1) v0))`:
    have hrew_v1 : inner = b.imp (b.dot (b.isNumP b.hd) b.tl)
        (b.isNumP (ackApp b ack (b.succT b.v1) b.v0)) := by
      simp only [inner, b.isNumP_dot, Basis.v1]
    rw [hrew_v1] at hInd
    exact h.imp_swap _ _ _ (h.allNP_vac_imp _ _ _ (form_isNumP_c h _) (form_isNumP_c h _) hInd)

/-- Instantiate compressed Ackermann totality at any fixed row `m`. -/
theorem ack_row_total_p {ack m : U} (ha : AckOpP b V ack) (hm : V (b.isNumP (b.ap b.k m))) :
    V (b.allNP (b.isNumP (b.dot (b.dot ack (b.push (b.ap b.k m) b.i)) b.hd))) := by
  let row := b.dot ack (b.push (b.ap b.k m) b.i)
  have h1 := h.mp _ _ hm (h.allNP_inst _ (b.ap b.k m) (h.form_allNP _ (form_isNumP_c h _)) (ack_total_p h ha))
  have hrew : b.dot (b.allNP (b.isNumP (ackApp b ack b.v1 b.v0))) (b.plug (b.ap b.k m)) =
      b.allNP (b.isNumP (b.dot row b.hd)) := by
    simp only [row, b.allNP_dot, b.isNumP_dot, ackApp_dot', Basis.v0, Basis.v1,
      Basis.lift, Basis.plug, b.hd_push, b.assoc, b.tl_push, b.push_dot, b.constant, b.left]
    rfl
  rwa [hrew] at h1

/-- Direct export of compressed Ackermann totality on any row `m` to guarded
`natGuard` inequalities via `nat_out_p` and pair projections `atom_snd`/`atom_fst`. -/
theorem ack_row_export_p {ack m : U} (ha : AckOpP b V ack) (hm : V (b.isNumP (b.ap b.k m))) :
    let row := b.dot ack (b.push (b.ap b.k m) b.i)
    b.le (b.ap b.natGuard (b.ap b.k b.i)) (b.ap b.natGuard (b.dot b.natTest row)) ∧
    b.le (b.ap b.natGuard (b.dot b.natTest row)) (b.ap b.natGuard (b.ap b.k b.i)) := by
  intro row
  have hrow := ack_row_total_p h ha hm
  have hrow_inst : V (b.imp (b.isNumP b.hd) (b.isNumP (b.dot row b.hd))) := by
    have e := h.allNP_inst _ b.hd (form_isNumP_c h _) hrow
    simpa only [row, b.isNumP_dot, b.assoc, Basis.plug, b.hd_push] using e
  have h_eq : V (b.imp (b.isNumP (b.dot row b.hd))
      (b.eqP (b.dot b.natTest (b.dot row b.hd)) (b.ap b.k b.i))) := by
    have e := h.atom_snd
      (b.push (b.dot b.natCast (b.dot row b.hd))
        (b.push (b.dot b.natTest (b.dot row b.hd)) (b.ap b.k b.i)))
      (b.push (b.dot row b.hd) (b.push (b.ap b.k b.i) (b.dot b.natTest (b.dot row b.hd))))
    rwa [b.tl_push, b.tl_push] at e
  have h_le_step : V (b.imp (b.eqP (b.dot b.natTest (b.dot row b.hd)) (b.ap b.k b.i))
      (b.atom (b.dot (b.dot b.natTest row) b.hd) (b.dot (b.ap b.k b.i) b.hd))) := by
    have e := h.atom_fst
      (b.push (b.dot b.natTest (b.dot row b.hd)) (b.ap b.k b.i))
      (b.push (b.ap b.k b.i) (b.dot b.natTest (b.dot row b.hd)))
    rw [b.hd_push, b.hd_push] at e
    simpa only [Basis.eqP, b.constant, b.assoc] using e
  have h_ge_step : V (b.imp (b.eqP (b.dot b.natTest (b.dot row b.hd)) (b.ap b.k b.i))
      (b.atom (b.dot (b.ap b.k b.i) b.hd) (b.dot (b.dot b.natTest row) b.hd))) := by
    have e := h.atom_snd
      (b.push (b.dot b.natTest (b.dot row b.hd)) (b.ap b.k b.i))
      (b.push (b.ap b.k b.i) (b.dot b.natTest (b.dot row b.hd)))
    rw [b.tl_push, b.tl_push] at e
    simpa only [Basis.eqP, b.constant, b.assoc] using e
  have hge : V (b.allNP (b.atom (b.dot (b.ap b.k b.i) b.hd) (b.dot (b.dot b.natTest row) b.hd))) :=
    h.gen_allNP _ (h.imp_trans _ _ _ hrow_inst (h.imp_trans _ _ _ h_eq h_ge_step))
  have hle : V (b.allNP (b.atom (b.dot (b.dot b.natTest row) b.hd) (b.dot (b.ap b.k b.i) b.hd))) :=
    h.gen_allNP _ (h.imp_trans _ _ _ hrow_inst (h.imp_trans _ _ _ h_eq h_le_step))
  exact ⟨h.nat_out_p _ _ hge, h.nat_out_p _ _ hle⟩

end CompressedAckermann

/-! ## Concrete `Completion` soundness of `Compressed` and `Restricted.ackFix` -/

section ConcreteCompressed
open PartrecCompiler (num)
open Restricted

local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)

/-- Soundness of the entire compressed positive two-level calculus in `Completion`,
obtained directly by combining `Shallow.Basis.checked`, `pairOrder_checked`, and
`wellFormedInv_checked` through `Compressed.ofClosed`. -/
theorem Compressed.checked : concrete.Compressed Valid :=
  Basis.Compressed.ofClosed Basis.checked pairOrder_checked wellFormedInv_checked

/-- Operational validation of `AckOpP` for `Restricted.ackFix`, transferred
pointwise from `ackFix_op_valid` (still zero `Acc` induction). -/
theorem ackFix_opP_valid : AckOpP concrete Valid ackFix := by
  have hop := ackFix_op_valid
  have ack_at (a c e : Completion) :
      app (ackApp concrete ackFix a c) e = app ackFix (pair (app a e) (app c e)) := by
    change app (comp ackFix (concrete.push a c)) e = _
    rw [comp_apply, push_at]
  constructor
  -- ax1
  · intro e
    obtain ⟨P, hP, hp⟩ := hop.ax1 e
    have hd : Decodes (app (concrete.allN (concrete.eq (ackApp concrete ackFix concrete.zeroT concrete.v0)
        (concrete.succT concrete.v0))) e)
        (∀ n : ℕ, app ackFix (pair (embed (num 0)) (embed (num n))) =
          app (embed (Algebra.denote Term.inr)) (embed (num n))) := by
      refine decodes_allN (P := fun u => app ackFix (pair (embed (num 0)) u) =
          app (embed (Algebra.denote Term.inr)) u) fun u => ?_
      have he := decodes_eq (ackApp concrete ackFix concrete.zeroT concrete.v0)
        (concrete.succT concrete.v0) (pair u e)
      rwa [ack_at, zeroT_at, v0_at, succT_at, v0_at] at he
    refine ⟨_, ?_, (Decodes.unique hd hP) ▸ hp⟩
    refine decodes_allNP (P := fun u => app ackFix (pair (embed (num 0)) u) =
        app (embed (Algebra.denote Term.inr)) u) fun u => ?_
    have he := decodes_eqP (ackApp concrete ackFix concrete.zeroT concrete.v0)
      (concrete.succT concrete.v0) (pair u e)
    rwa [ack_at, zeroT_at, v0_at, succT_at, v0_at] at he
  -- ax2
  · intro e
    obtain ⟨P, hP, hp⟩ := hop.ax2 e
    have hd : Decodes (app (concrete.allN (concrete.eq
        (ackApp concrete ackFix (concrete.succT concrete.v0) concrete.zeroT)
        (ackApp concrete ackFix concrete.v0 (concrete.succT concrete.zeroT)))) e)
        (∀ m : ℕ, app ackFix (pair (app (embed (Algebra.denote Term.inr)) (embed (num m))) (embed (num 0))) =
          app ackFix (pair (embed (num m)) (app (embed (Algebra.denote Term.inr)) (embed (num 0))))) := by
      refine decodes_allN (P := fun u =>
          app ackFix (pair (app (embed (Algebra.denote Term.inr)) u) (embed (num 0))) =
          app ackFix (pair u (app (embed (Algebra.denote Term.inr)) (embed (num 0))))) fun u => ?_
      have he := decodes_eq (ackApp concrete ackFix (concrete.succT concrete.v0) concrete.zeroT)
        (ackApp concrete ackFix concrete.v0 (concrete.succT concrete.zeroT)) (pair u e)
      rwa [ack_at, ack_at, succT_at, succT_at, zeroT_at, v0_at] at he
    refine ⟨_, ?_, (Decodes.unique hd hP) ▸ hp⟩
    refine decodes_allNP (P := fun u =>
        app ackFix (pair (app (embed (Algebra.denote Term.inr)) u) (embed (num 0))) =
        app ackFix (pair u (app (embed (Algebra.denote Term.inr)) (embed (num 0))))) fun u => ?_
    have he := decodes_eqP (ackApp concrete ackFix (concrete.succT concrete.v0) concrete.zeroT)
      (ackApp concrete ackFix concrete.v0 (concrete.succT concrete.zeroT)) (pair u e)
    rwa [ack_at, ack_at, succT_at, succT_at, zeroT_at, v0_at] at he
  -- ax3
  · intro e
    obtain ⟨P, hP, hp⟩ := hop.ax3 e
    have hd : Decodes (app (concrete.allN (concrete.allN
        (concrete.imp (concrete.isNum (ackApp concrete ackFix (concrete.succT concrete.v1) concrete.v0))
          (concrete.eq (ackApp concrete ackFix (concrete.succT concrete.v1) (concrete.succT concrete.v0))
            (ackApp concrete ackFix concrete.v1 (ackApp concrete ackFix (concrete.succT concrete.v1) concrete.v0)))))) e)
        (∀ m n : ℕ,
          Cut.number (app ackFix (pair (app (embed (Algebra.denote Term.inr)) (embed (num m))) (embed (num n)))) →
          app ackFix (pair (app (embed (Algebra.denote Term.inr)) (embed (num m)))
            (app (embed (Algebra.denote Term.inr)) (embed (num n)))) =
          app ackFix (pair (embed (num m)) (app ackFix (pair (app (embed (Algebra.denote Term.inr)) (embed (num m)))
            (embed (num n)))))) := by
      refine decodes_allN (P := fun x => ∀ n : ℕ,
          Cut.number (app ackFix (pair (app (embed (Algebra.denote Term.inr)) x) (embed (num n)))) →
          app ackFix (pair (app (embed (Algebra.denote Term.inr)) x)
            (app (embed (Algebra.denote Term.inr)) (embed (num n)))) =
          app ackFix (pair x (app ackFix (pair (app (embed (Algebra.denote Term.inr)) x)
            (embed (num n)))))) fun x =>
        decodes_allN (P := fun y =>
          Cut.number (app ackFix (pair (app (embed (Algebra.denote Term.inr)) x) y)) →
          app ackFix (pair (app (embed (Algebra.denote Term.inr)) x)
            (app (embed (Algebra.denote Term.inr)) y)) =
          app ackFix (pair x (app ackFix (pair (app (embed (Algebra.denote Term.inr)) x) y)))) fun y => ?_
      rw [imp_at]
      have hn := decodes_isNum (ackApp concrete ackFix (concrete.succT concrete.v1) concrete.v0) (pair y (pair x e))
      have he := decodes_eq
        (ackApp concrete ackFix (concrete.succT concrete.v1) (concrete.succT concrete.v0))
        (ackApp concrete ackFix concrete.v1 (ackApp concrete ackFix (concrete.succT concrete.v1) concrete.v0))
        (pair y (pair x e))
      rw [ack_at, succT_at, v1_at, v0_at] at hn
      rw [ack_at, ack_at, ack_at, succT_at, succT_at, v1_at, v0_at] at he
      exact .imp hn he
    refine ⟨_, ?_, (Decodes.unique hd hP) ▸ hp⟩
    refine decodes_allNP (P := fun x => ∀ n : ℕ,
        Cut.number (app ackFix (pair (app (embed (Algebra.denote Term.inr)) x) (embed (num n)))) →
        app ackFix (pair (app (embed (Algebra.denote Term.inr)) x)
          (app (embed (Algebra.denote Term.inr)) (embed (num n)))) =
        app ackFix (pair x (app ackFix (pair (app (embed (Algebra.denote Term.inr)) x)
          (embed (num n)))))) fun x =>
      decodes_allNP (P := fun y =>
        Cut.number (app ackFix (pair (app (embed (Algebra.denote Term.inr)) x) y)) →
        app ackFix (pair (app (embed (Algebra.denote Term.inr)) x)
          (app (embed (Algebra.denote Term.inr)) y)) =
        app ackFix (pair x (app ackFix (pair (app (embed (Algebra.denote Term.inr)) x) y)))) fun y => ?_
    rw [imp_at]
    have hn := decodes_isNumP (ackApp concrete ackFix (concrete.succT concrete.v1) concrete.v0) (pair y (pair x e))
    have he := decodes_eqP
      (ackApp concrete ackFix (concrete.succT concrete.v1) (concrete.succT concrete.v0))
      (ackApp concrete ackFix concrete.v1 (ackApp concrete ackFix (concrete.succT concrete.v1) concrete.v0))
      (pair y (pair x e))
    rw [ack_at, succT_at, v1_at, v0_at] at hn
    rw [ack_at, ack_at, ack_at, succT_at, succT_at, v1_at, v0_at] at he
    exact .imp hn he

private theorem isNumP_const (m : ℕ) : Valid (concrete.isNumP (app K (embed (num m)))) := by
  intro e
  refine ⟨Cut.number (embed (num m)), ?_, (Cut.number_iff _).mpr ⟨m, rfl⟩⟩
  have h := decodes_isNumP (app K (embed (num m))) e
  rwa [k_apply] at h

/-- **Priority 3 (compressed guarded SKJA export):** For every `m : ℕ`,
compressed Ackermann totality exports directly via `nat_out_p` to
`G (natTest ∘ ackRow m) = G (K I)` using zero `neg`, `fls`, `conj`, or
`comprehension`. -/
theorem ackFix_row_guard_p (m : ℕ) :
    app (embed Completion.natGuard) (comp (embed DiscreteTestable.nat.test) (ackRow m)) =
      app (embed Completion.natGuard) (app K I) := by
  obtain ⟨h1, h2⟩ := ack_row_export_p Compressed.checked ackFix_opP_valid (isNumP_const m)
  exact le_antisymm h2 h1

/-- **Priority 3 (compressed pointwise totality):** `Restricted.ackFix`
evaluates to a finite Scott numeral on every pair `(num m, num n)`, derived
purely from `ack_total_p Compressed.checked ackFix_opP_valid`. -/
theorem ackFix_total_from_compressed (m n : ℕ) :
    ∃ k : ℕ, app ackFix (embed (Algebra.pair (num m) (num n))) = embed (num k) := by
  have htot := ack_total_p Compressed.checked ackFix_opP_valid
  obtain ⟨P, hP, hp⟩ := htot BOT
  have ack_at (a c e : Completion) :
      app (ackApp concrete ackFix a c) e = app ackFix (pair (app a e) (app c e)) := by
    change app (comp ackFix (concrete.push a c)) e = _
    rw [comp_apply, push_at]
  have hd : Decodes (app (concrete.allNP (concrete.allNP (concrete.isNumP
      (ackApp concrete ackFix concrete.v1 concrete.v0)))) BOT)
      (∀ m n : ℕ, Cut.number (app ackFix (pair (embed (num m)) (embed (num n))))) := by
    refine decodes_allNP (P := fun x => ∀ n : ℕ, Cut.number (app ackFix (pair x (embed (num n)))))
      fun x => decodes_allNP (P := fun y => Cut.number (app ackFix (pair x y))) fun y => ?_
    have hn := decodes_isNumP (ackApp concrete ackFix concrete.v1 concrete.v0) (pair y (pair x BOT))
    rwa [ack_at, v1_at, v0_at] at hn
  have hnum := ((Decodes.unique hd hP) ▸ hp) m n
  have hpair : pair (embed (num m)) (embed (num n)) = embed (Algebra.pair (num m) (num n)) := by
    rw [pair, app_embed, app_embed]; rfl
  rw [hpair] at hnum
  exact (Cut.number_iff _).mp hnum

end ConcreteCompressed
end Hstar.Observation.Completion.Shallow
