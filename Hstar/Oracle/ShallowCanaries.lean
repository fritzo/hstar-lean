module

public import Hstar.Oracle.ShallowLogic
public import Hstar.Oracle.ChurchSearch
import Hstar.Oracle.CompletedOrder

/-! # Native combinator canaries in `Shallow.Basis.Closed`

Demonstrates the fourth hard constraint — a direct, shallow connection between
the second-order arithmetic core (`comprehension` + `set_induct`) and actual
SKJA combinators — without `OpenBasis` or any auxiliary export predicate:

1. **Formula induction (`formula_induct_ctx`, `formula_induct`):** Derived
   directly inside `Shallow.Basis.Closed` from `comprehension` and `set_induct`.
2. **Canary 1 (`ack_total`, `ack_row_export`, `ackFix_total_from_shallow`,
   `ackFix_row_guard`):** Starts solely from the three 1-step operational
   unfolding equations of the pure SKJ Ackermann combinator `Restricted.ackFix`
   (validated with zero `Acc` induction), derives nested totality inside
   `Shallow.Basis.Closed`, and exports guarded SKJA equations via `nat_out`.
3. **Canary 2 (`search_export`, `ackFix_search_terminates`):** Exports
   `∀ n, ∃ m, f n = g m` directly to `G (natRangeCheck f g) = G (K I)` for
   unbounded Scott-closure search `Orbit.search INR`, using only `nat_out`
   and `leibniz` (zero extra predicates or export rules), instantiated on
   every row of `Restricted.ackFix`.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Shallow

open Basis (concrete Valid Decodes checked push_at hd_pair tl_pair v0_at v1_at
  zeroT_at succT_at atom_at imp_at all_at decodes_eq decodes_isNum decodes_allN)

/-! ## Derived helpers and formula induction inside `Shallow.Basis.Closed` -/

section Canaries
variable {U : Type} {b : Basis U} {V : U → Prop} (h : b.Closed V)
include h

private theorem lift_valid {g p : U} (hg : b.Form V g) (hp : b.Form V p) (d : V p) :
    V (b.imp g p) :=
  h.mp _ _ d (h.k_ax p g hp hg)

private theorem ctx_mp {g p q : U} (hg : b.Form V g) (hp : b.Form V p) (hq : b.Form V q)
    (df : V (b.imp g (b.imp p q))) (da : V (b.imp g p)) : V (b.imp g q) :=
  h.mp _ _ da (h.mp _ _ df (h.s_rule hg hp hq))

private theorem ctx_gen_all {g p : U} (hg : b.Form V g) (hp : b.Form V p)
    (d : V (b.imp (b.dot g b.tl) p)) : V (b.imp g (b.all p)) := by
  have h1 := h.gen _ d
  have h2 := h.mp _ _ h1 (h.dist_all _ _ (h.form_sub hg b.tl) hp)
  exact h.imp_trans hg (h.form_all _ (h.form_sub hg b.tl)) (h.form_all _ hp) (h.vac g hg) h2

private theorem ctx_gen_allN {g p : U} (hg : b.Form V g) (hp : b.Form V p)
    (d : V (b.imp (b.dot g b.tl) (b.imp (b.isNum b.hd) p))) : V (b.imp g (b.allN p)) :=
  ctx_gen_all h hg (h.form_imp _ _ (h.form_isNum b.hd) hp) d

private theorem allN_inst {g φ a : U} (hg : b.Form V g) (hφ : b.Form V φ)
    (hd : V (b.imp g (b.allN φ))) (hn : V (b.imp g (b.isNum a))) :
    V (b.imp g (b.dot φ (b.plug a))) := by
  have hi : V (b.imp (b.allN φ) (b.imp (b.isNum a) (b.dot φ (b.plug a)))) := by
    have e := h.inst (b.imp (b.isNum b.hd) φ) a (h.form_imp _ _ (h.form_isNum _) hφ)
    rwa [b.imp_dot, b.isNum_dot, Basis.plug, b.hd_push] at e
  have h1 := h.imp_trans hg (h.form_allN hφ) (h.form_imp _ _ (h.form_isNum a) (h.form_sub hφ _)) hd hi
  exact ctx_mp h hg (h.form_isNum a) (h.form_sub hφ _) h1 hn

private theorem allN_inst_closed {g φ a : U} (hg : b.Form V g) (hφ : b.Form V φ)
    (hd : V (b.allN φ)) (hn : V (b.imp g (b.isNum a))) :
    V (b.imp g (b.dot φ (b.plug a))) :=
  allN_inst h hg hφ (lift_valid h hg (h.form_allN hφ) hd) hn

private theorem allN_mp {g p q : U} (hg : b.Form V g) (hp : b.Form V p) (hq : b.Form V q)
    (df : V (b.imp g (b.allN (b.imp p q)))) (da : V (b.imp g (b.allN p))) :
    V (b.imp g (b.allN q)) := by
  have hn := h.form_isNum b.hd
  have hs := h.s_rule hn hp hq
  have h2 := h.gen _ hs
  have h3 := h.mp _ _ h2 (h.dist_all _ _ (h.form_imp _ _ hn (h.form_imp _ _ hp hq))
    (h.form_imp _ _ (h.form_imp _ _ hn hp) (h.form_imp _ _ hn hq)))
  have h4 := h.imp_trans (h.form_allN (h.form_imp _ _ hp hq))
    (h.form_all _ (h.form_imp _ _ (h.form_imp _ _ hn hp) (h.form_imp _ _ hn hq)))
    (h.form_imp _ _ (h.form_allN hp) (h.form_allN hq))
    h3 (h.dist_all _ _ (h.form_imp _ _ hn hp) (h.form_imp _ _ hn hq))
  have h5 := h.imp_trans hg (h.form_allN (h.form_imp _ _ hp hq))
    (h.form_imp _ _ (h.form_allN hp) (h.form_allN hq)) df h4
  exact ctx_mp h hg (h.form_allN hp) (h.form_allN hq) h5 da

private theorem exists_elim {g φ ψ : U} (hg : b.Form V g) (hφ : b.Form V φ) (hψ : b.Form V ψ)
    (hex : V (b.imp g (b.existsS φ)))
    (hstep : V (b.imp (b.dot g b.tl) (b.imp φ (b.dot ψ b.tl)))) :
    V (b.imp g ψ) := by
  have hg' := h.form_sub hg b.tl
  have hψ' := h.form_sub hψ b.tl
  have hflip : V (b.imp (b.dot g b.tl) (b.imp (b.neg (b.dot ψ b.tl)) (b.neg φ))) := by
    have hc : V (b.imp (b.imp φ (b.dot ψ b.tl)) (b.imp (b.neg (b.dot ψ b.tl)) (b.neg φ))) := by
      have h1 := h.imp_comp hφ hψ' h.form_fls
      exact h.mp _ _ h1 (h.imp_flip (h.form_neg hψ') (h.form_imp _ _ hφ hψ') (h.form_neg hφ))
    exact h.imp_trans hg' (h.form_imp _ _ hφ hψ') (h.form_imp _ _ (h.form_neg hψ') (h.form_neg hφ))
      hstep hc
  have h1 : V (b.imp (b.dot g b.tl) (b.imp (b.dot (b.neg ψ) b.tl) (b.neg φ))) := by
    rwa [b.neg_dot]
  have h3 : V (b.imp g (b.all (b.imp (b.dot (b.neg ψ) b.tl) (b.neg φ)))) :=
    ctx_gen_all h hg (h.form_imp _ _ (h.form_sub (h.form_neg hψ) b.tl) (h.form_neg hφ)) h1
  have h4 : V (b.imp (b.all (b.imp (b.dot (b.neg ψ) b.tl) (b.neg φ)))
      (b.imp (b.neg ψ) (b.all (b.neg φ)))) := by
    have hd := h.dist_all _ _ (h.form_sub (h.form_neg hψ) b.tl) (h.form_neg hφ)
    have hv := h.vac (b.neg ψ) (h.form_neg hψ)
    have hc := h.imp_comp (h.form_neg hψ) (h.form_all _ (h.form_sub (h.form_neg hψ) b.tl))
      (h.form_all _ (h.form_neg hφ))
    have hc2 := h.mp _ _ hv (h.mp _ _ hc
      (h.imp_flip (h.form_imp _ _ (h.form_all _ (h.form_sub (h.form_neg hψ) b.tl))
          (h.form_all _ (h.form_neg hφ)))
        (h.form_imp _ _ (h.form_neg hψ) (h.form_all _ (h.form_sub (h.form_neg hψ) b.tl)))
        (h.form_imp _ _ (h.form_neg hψ) (h.form_all _ (h.form_neg hφ)))))
    exact h.imp_trans (h.form_all _ (h.form_imp _ _ (h.form_sub (h.form_neg hψ) b.tl) (h.form_neg hφ)))
      (h.form_imp _ _ (h.form_all _ (h.form_sub (h.form_neg hψ) b.tl)) (h.form_all _ (h.form_neg hφ)))
      (h.form_imp _ _ (h.form_neg hψ) (h.form_all _ (h.form_neg hφ))) hd hc2
  have h5 : V (b.imp g (b.imp (b.neg ψ) (b.all (b.neg φ)))) :=
    h.imp_trans hg (h.form_all _ (h.form_imp _ _ (h.form_sub (h.form_neg hψ) b.tl) (h.form_neg hφ)))
      (h.form_imp _ _ (h.form_neg hψ) (h.form_all _ (h.form_neg hφ))) h3 h4
  have h6 : V (b.imp (b.imp (b.neg ψ) (b.all (b.neg φ))) (b.imp (b.existsS φ) (b.neg (b.neg ψ)))) := by
    have hc := h.imp_comp (h.form_neg hψ) (h.form_all _ (h.form_neg hφ)) h.form_fls
    exact h.mp _ _ hc (h.imp_flip (h.form_existsS hφ)
      (h.form_imp _ _ (h.form_neg hψ) (h.form_all _ (h.form_neg hφ)))
      (h.form_neg (h.form_neg hψ)))
  have h7 : V (b.imp g (b.imp (b.existsS φ) (b.neg (b.neg ψ)))) :=
    h.imp_trans hg (h.form_imp _ _ (h.form_neg hψ) (h.form_all _ (h.form_neg hφ)))
      (h.form_imp _ _ (h.form_existsS hφ) (h.form_neg (h.form_neg hψ))) h5 h6
  have h8 : V (b.imp g (b.neg (b.neg ψ))) := ctx_mp h hg (h.form_existsS hφ) (h.form_neg (h.form_neg hψ)) h7 hex
  exact h.imp_trans hg (h.form_neg (h.form_neg hψ)) hψ h8 (h.dne ψ hψ)

private theorem existsN_elim {g φ ψ : U} (hg : b.Form V g) (hφ : b.Form V φ) (hψ : b.Form V ψ)
    (hex : V (b.imp g (b.neg (b.allN (b.neg φ)))))
    (hstep : V (b.imp (b.dot g b.tl) (b.imp (b.isNum b.hd) (b.imp φ (b.dot ψ b.tl))))) :
    V (b.imp g ψ) := by
  -- From `g[tl] → isNum hd → φ → ψ[tl]`, deduce `g → ¬ψ → ∀N. ¬φ`, hence `g → ¬(∀N. ¬φ) → ¬¬ψ → ψ`.
  have hg' := h.form_sub hg b.tl
  have hn := h.form_isNum b.hd
  have hψ' := h.form_sub hψ b.tl
  have hcontra : V (b.imp (b.imp φ (b.dot ψ b.tl)) (b.imp (b.neg (b.dot ψ b.tl)) (b.neg φ))) := by
    have hc := h.imp_comp hφ hψ' h.form_fls
    exact h.mp _ _ hc (h.imp_flip (h.form_neg hψ') (h.form_imp _ _ hφ hψ') (h.form_neg hφ))
  have h1 : V (b.imp (b.dot g b.tl) (b.imp (b.isNum b.hd) (b.imp (b.neg (b.dot ψ b.tl)) (b.neg φ)))) := by
    have hcomp := h.mp _ _ hcontra (h.imp_comp hn (h.form_imp _ _ hφ hψ')
      (h.form_imp _ _ (h.form_neg hψ') (h.form_neg hφ)))
    exact h.imp_trans hg' (h.form_imp _ _ hn (h.form_imp _ _ hφ hψ'))
      (h.form_imp _ _ hn (h.form_imp _ _ (h.form_neg hψ') (h.form_neg hφ))) hstep hcomp
  have h2 : V (b.imp (b.dot g b.tl) (b.imp (b.neg (b.dot ψ b.tl)) (b.imp (b.isNum b.hd) (b.neg φ)))) := by
    have hf := h.imp_flip hn (h.form_neg hψ') (h.form_neg hφ)
    exact h.imp_trans hg' (h.form_imp _ _ hn (h.form_imp _ _ (h.form_neg hψ') (h.form_neg hφ)))
      (h.form_imp _ _ (h.form_neg hψ') (h.form_imp _ _ hn (h.form_neg hφ))) h1 hf
  have h2' : V (b.imp (b.dot g b.tl) (b.imp (b.dot (b.neg ψ) b.tl) (b.imp (b.isNum b.hd) (b.neg φ)))) := by
    rwa [b.neg_dot]
  have h3 : V (b.imp g (b.all (b.imp (b.dot (b.neg ψ) b.tl) (b.imp (b.isNum b.hd) (b.neg φ))))) :=
    ctx_gen_all h hg (h.form_imp _ _ (h.form_sub (h.form_neg hψ) b.tl) (h.form_imp _ _ hn (h.form_neg hφ))) h2'
  have h4 : V (b.imp (b.all (b.imp (b.dot (b.neg ψ) b.tl) (b.imp (b.isNum b.hd) (b.neg φ))))
      (b.imp (b.neg ψ) (b.allN (b.neg φ)))) := by
    have hd := h.dist_all _ _ (h.form_sub (h.form_neg hψ) b.tl) (h.form_imp _ _ hn (h.form_neg hφ))
    have hv := h.vac (b.neg ψ) (h.form_neg hψ)
    have hc := h.imp_comp (h.form_neg hψ) (h.form_all _ (h.form_sub (h.form_neg hψ) b.tl))
      (h.form_allN (h.form_neg hφ))
    have hc2 := h.mp _ _ hv (h.mp _ _ hc
      (h.imp_flip (h.form_imp _ _ (h.form_all _ (h.form_sub (h.form_neg hψ) b.tl))
          (h.form_allN (h.form_neg hφ)))
        (h.form_imp _ _ (h.form_neg hψ) (h.form_all _ (h.form_sub (h.form_neg hψ) b.tl)))
        (h.form_imp _ _ (h.form_neg hψ) (h.form_allN (h.form_neg hφ)))))
    exact h.imp_trans (h.form_all _ (h.form_imp _ _ (h.form_sub (h.form_neg hψ) b.tl) (h.form_imp _ _ hn (h.form_neg hφ))))
      (h.form_imp _ _ (h.form_all _ (h.form_sub (h.form_neg hψ) b.tl)) (h.form_allN (h.form_neg hφ)))
      (h.form_imp _ _ (h.form_neg hψ) (h.form_allN (h.form_neg hφ))) hd hc2
  have h5 : V (b.imp g (b.imp (b.neg ψ) (b.allN (b.neg φ)))) :=
    h.imp_trans hg
      (h.form_all _ (h.form_imp _ _ (h.form_sub (h.form_neg hψ) b.tl) (h.form_imp _ _ hn (h.form_neg hφ))))
      (h.form_imp _ _ (h.form_neg hψ) (h.form_allN (h.form_neg hφ))) h3 h4
  have h6 : V (b.imp (b.imp (b.neg ψ) (b.allN (b.neg φ)))
      (b.imp (b.neg (b.allN (b.neg φ))) (b.neg (b.neg ψ)))) := by
    have hc := h.imp_comp (h.form_neg hψ) (h.form_allN (h.form_neg hφ)) h.form_fls
    exact h.mp _ _ hc (h.imp_flip (h.form_neg (h.form_allN (h.form_neg hφ)))
      (h.form_imp _ _ (h.form_neg hψ) (h.form_allN (h.form_neg hφ)))
      (h.form_neg (h.form_neg hψ)))
  have h7 : V (b.imp g (b.imp (b.neg (b.allN (b.neg φ))) (b.neg (b.neg ψ)))) :=
    h.imp_trans hg (h.form_imp _ _ (h.form_neg hψ) (h.form_allN (h.form_neg hφ)))
      (h.form_imp _ _ (h.form_neg (h.form_allN (h.form_neg hφ))) (h.form_neg (h.form_neg hψ))) h5 h6
  have h8 : V (b.imp g (b.neg (b.neg ψ))) :=
    ctx_mp h hg (h.form_neg (h.form_allN (h.form_neg hφ))) (h.form_neg (h.form_neg hψ)) h7 hex
  exact h.imp_trans hg (h.form_neg (h.form_neg hψ)) hψ h8 (h.dne ψ hψ)

/-- **Derived parameterized formula induction inside `Shallow.Basis.Closed`:**
Combines 1-variable `comprehension` with 0-variable `set_induct` to induct on
any open formula `φ` under an arbitrary ambient hypothesis `g`. -/
theorem formula_induct_ctx {g φ : U} (hg : b.Form V g) (hφ : b.Form V φ)
    (hbase : V (b.imp g (b.dot φ (b.plug b.zeroT))))
    (hstep : V (b.imp g (b.allN (b.imp φ (b.dot φ (b.push (b.succT b.hd) b.tl)))))) :
    V (b.imp g (b.allN φ)) := by
  let ψ := b.allN φ
  have hψ : b.Form V ψ := h.form_allN hφ
  let φ2 := b.dot φ (b.push b.hd (b.dot b.tl b.tl))
  have hφ2 : b.Form V φ2 := h.form_sub hφ _
  let D := b.allN (b.iff (b.mem b.v0 b.v1) φ2)
  have hD : b.Form V D := h.form_allN (h.form_iff (h.form_mem _ _) hφ2)
  have hex : V (b.imp g (b.existsS D)) := lift_valid h hg (h.form_existsS hD) (h.comprehension φ hφ)
  refine exists_elim h hg hD hψ hex ?_
  have hg' := h.form_sub hg b.tl
  have hψ' := h.form_sub hψ b.tl
  have hD_fwd : V (b.imp D (b.allN (b.imp (b.mem b.v0 b.v1) φ2))) := by
    have hL := h.conj_left (h.form_imp _ _ (h.form_mem b.v0 b.v1) hφ2)
      (h.form_imp _ _ hφ2 (h.form_mem b.v0 b.v1))
    have hc := h.mp _ _ hL (h.imp_comp (h.form_isNum b.hd) (h.form_iff (h.form_mem b.v0 b.v1) hφ2)
      (h.form_imp _ _ (h.form_mem b.v0 b.v1) hφ2))
    exact h.mp _ _ (h.gen _ hc)
      (h.dist_all _ _ (h.form_imp _ _ (h.form_isNum b.hd) (h.form_iff (h.form_mem b.v0 b.v1) hφ2))
        (h.form_imp _ _ (h.form_isNum b.hd) (h.form_imp _ _ (h.form_mem b.v0 b.v1) hφ2)))
  have hD_bwd : V (b.imp D (b.allN (b.imp φ2 (b.mem b.v0 b.v1)))) := by
    have hR := h.conj_right (h.form_imp _ _ (h.form_mem b.v0 b.v1) hφ2)
      (h.form_imp _ _ hφ2 (h.form_mem b.v0 b.v1))
    have hc := h.mp _ _ hR (h.imp_comp (h.form_isNum b.hd) (h.form_iff (h.form_mem b.v0 b.v1) hφ2)
      (h.form_imp _ _ hφ2 (h.form_mem b.v0 b.v1)))
    exact h.mp _ _ (h.gen _ hc)
      (h.dist_all _ _ (h.form_imp _ _ (h.form_isNum b.hd) (h.form_iff (h.form_mem b.v0 b.v1) hφ2))
        (h.form_imp _ _ (h.form_isNum b.hd) (h.form_imp _ _ hφ2 (h.form_mem b.v0 b.v1))))
  have hind : V (b.imp (b.mem b.zeroT b.v0)
      (b.imp (b.allN (b.imp (b.mem b.v0 b.v1) (b.mem (b.succT b.v0) b.v1)))
        (b.allN (b.mem b.v0 b.v1)))) := by
    have hbody : b.Form V (b.imp (b.mem b.zeroT b.v0)
        (b.imp (b.allN (b.imp (b.mem b.v0 b.v1) (b.mem (b.succT b.v0) b.v1)))
          (b.allN (b.mem b.v0 b.v1)))) :=
      h.form_imp _ _ (h.form_mem _ _)
        (h.form_imp _ _ (h.form_allN (h.form_imp _ _ (h.form_mem _ _) (h.form_mem _ _)))
          (h.form_allN (h.form_mem _ _)))
    have hi := h.mp _ _ h.set_induct (h.inst _ b.v0 hbody)
    have hrew : b.dot (b.imp (b.mem b.zeroT b.v0)
        (b.imp (b.allN (b.imp (b.mem b.v0 b.v1) (b.mem (b.succT b.v0) b.v1)))
          (b.allN (b.mem b.v0 b.v1)))) (b.plug b.v0) =
        b.imp (b.mem b.zeroT b.v0)
          (b.imp (b.allN (b.imp (b.mem b.v0 b.v1) (b.mem (b.succT b.v0) b.v1)))
            (b.allN (b.mem b.v0 b.v1))) := by
      simp only [b.imp_dot, b.mem_dot, b.zeroT_dot, b.allN_dot, b.succT_dot,
        Basis.v0, Basis.v1, Basis.plug, Basis.lift, b.hd_push, b.assoc, b.tl_push]
      rw [← b.assoc, b.hd_push]
    rwa [hrew] at hi
  let G := b.conj (b.dot g b.tl) D
  have hG : b.Form V G := h.form_conj hg' hD
  have hG_g : V (b.imp G (b.dot g b.tl)) := h.conj_left hg' hD
  have hG_D : V (b.imp G D) := h.conj_right hg' hD
  have hG_base : V (b.imp G (b.mem b.zeroT b.v0)) := by
    have hb1 : V (b.imp (b.dot g b.tl) (b.dot φ (b.push b.zeroT b.tl))) := by
      have e := h.sub _ b.tl hbase
      rw [b.imp_dot, b.assoc, Basis.plug, b.push_dot, b.zeroT_dot, b.left] at e
      exact e
    have hb2 : V (b.imp G (b.dot φ (b.push b.zeroT b.tl))) :=
      h.imp_trans hG hg' (h.form_sub hφ _) hG_g hb1
    have hDb0 : V (b.imp G (b.imp (b.dot φ (b.push b.zeroT b.tl)) (b.mem b.zeroT b.v0))) := by
      have h1 := allN_inst h hG (h.form_imp _ _ hφ2 (h.form_mem b.v0 b.v1))
        (h.imp_trans hG hD (h.form_allN (h.form_imp _ _ hφ2 (h.form_mem b.v0 b.v1))) hG_D hD_bwd)
        (lift_valid h hG (h.form_isNum _) h.num_zero)
      have hrew : b.dot (b.imp φ2 (b.mem b.v0 b.v1)) (b.plug b.zeroT) =
          b.imp (b.dot φ (b.push b.zeroT b.tl)) (b.mem b.zeroT b.v0) := by
        simp only [φ2, b.imp_dot, b.mem_dot, b.assoc, Basis.plug, Basis.v0, Basis.v1,
          b.push_dot, b.hd_push, b.tl_push, b.right]
      rwa [hrew] at h1
    exact ctx_mp h hG (h.form_sub hφ _) (h.form_mem _ _) hDb0 hb2
  have hG_step : V (b.imp G (b.allN (b.imp (b.mem b.v0 b.v1) (b.mem (b.succT b.v0) b.v1)))) := by
    refine ctx_gen_allN h hG (h.form_imp _ _ (h.form_mem b.v0 b.v1) (h.form_mem (b.succT b.v0) b.v1)) ?_
    let G1 := b.conj (b.dot G b.tl) (b.isNum b.hd)
    have hG1 : b.Form V G1 := h.form_conj (h.form_sub hG b.tl) (h.form_isNum b.hd)
    have hG1_G : V (b.imp G1 (b.dot G b.tl)) := h.conj_left (h.form_sub hG b.tl) (h.form_isNum b.hd)
    have hG1_n : V (b.imp G1 (b.isNum b.hd)) := h.conj_right (h.form_sub hG b.tl) (h.form_isNum b.hd)
    have hG1_sn : V (b.imp G1 (b.isNum (b.succT b.hd))) := by
      have e := allN_inst_closed h hG1 (h.form_isNum _) h.num_succ hG1_n
      rwa [b.isNum_dot, b.succT_dot, Basis.v0, Basis.plug, b.hd_push] at e
    have h_a : V (b.imp G1 (b.imp (b.mem b.v0 b.v1) φ2)) := by
      have h1 : V (b.imp (b.dot G b.tl) (b.dot (b.allN (b.imp (b.mem b.v0 b.v1) φ2)) b.tl)) := by
        have e := h.sub _ b.tl (h.imp_trans hG hD
          (h.form_allN (h.form_imp _ _ (h.form_mem b.v0 b.v1) hφ2)) hG_D hD_fwd)
        rwa [b.imp_dot] at e
      rw [b.allN_dot] at h1
      have h2 := allN_inst h hG1 (h.form_sub (h.form_imp _ _ (h.form_mem b.v0 b.v1) hφ2) (b.lift b.tl))
        (h.imp_trans hG1 (h.form_sub hG b.tl)
          (h.form_allN (h.form_sub (h.form_imp _ _ (h.form_mem b.v0 b.v1) hφ2) (b.lift b.tl)))
          hG1_G h1) hG1_n
      have hrew : b.dot (b.dot (b.imp (b.mem b.v0 b.v1) φ2) (b.lift b.tl)) (b.plug b.hd) =
          b.imp (b.mem b.v0 b.v1) φ2 := by
        simp only [φ2, b.imp_dot, b.mem_dot, b.assoc, Basis.v0, Basis.v1, Basis.lift, Basis.plug,
          b.push_dot, b.hd_push, b.tl_push, b.right]
      rwa [hrew] at h2
    let φ2s := b.dot φ (b.push (b.succT b.hd) (b.dot b.tl b.tl))
    have hφ2s : b.Form V φ2s := h.form_sub hφ _
    have h_b : V (b.imp G1 (b.imp φ2 φ2s)) := by
      have h1 : V (b.imp (b.dot g (b.dot b.tl b.tl))
          (b.dot (b.allN (b.imp φ (b.dot φ (b.push (b.succT b.hd) b.tl)))) (b.dot b.tl b.tl))) := by
        have e := h.sub _ (b.dot b.tl b.tl) hstep
        rwa [b.imp_dot] at e
      rw [b.allN_dot] at h1
      have hG1_g2 : V (b.imp G1 (b.dot g (b.dot b.tl b.tl))) := by
        have e := h.sub _ b.tl hG_g
        rw [b.imp_dot, b.assoc] at e
        exact h.imp_trans hG1 (h.form_sub hG b.tl) (h.form_sub hg _) hG1_G e
      have h2 := allN_inst h hG1
        (h.form_sub (h.form_imp _ _ hφ (h.form_sub hφ _)) (b.lift (b.dot b.tl b.tl)))
        (h.imp_trans hG1 (h.form_sub hg _)
          (h.form_allN (h.form_sub (h.form_imp _ _ hφ (h.form_sub hφ _)) (b.lift (b.dot b.tl b.tl))))
          hG1_g2 h1) hG1_n
      have hrew : b.dot (b.dot (b.imp φ (b.dot φ (b.push (b.succT b.hd) b.tl)))
          (b.lift (b.dot b.tl b.tl))) (b.plug b.hd) = b.imp φ2 φ2s := by
        simp only [φ2, φ2s, b.imp_dot, b.assoc, Basis.lift, Basis.plug, b.push_dot,
          b.hd_push, b.tl_push, b.succT_dot, b.right]
      rwa [hrew] at h2
    have h_c : V (b.imp G1 (b.imp φ2s (b.mem (b.succT b.v0) b.v1))) := by
      have h1 : V (b.imp (b.dot G b.tl) (b.dot (b.allN (b.imp φ2 (b.mem b.v0 b.v1))) b.tl)) := by
        have e := h.sub _ b.tl (h.imp_trans hG hD
          (h.form_allN (h.form_imp _ _ hφ2 (h.form_mem b.v0 b.v1))) hG_D hD_bwd)
        rwa [b.imp_dot] at e
      rw [b.allN_dot] at h1
      have h2 := allN_inst h hG1 (h.form_sub (h.form_imp _ _ hφ2 (h.form_mem b.v0 b.v1)) (b.lift b.tl))
        (h.imp_trans hG1 (h.form_sub hG b.tl)
          (h.form_allN (h.form_sub (h.form_imp _ _ hφ2 (h.form_mem b.v0 b.v1)) (b.lift b.tl)))
          hG1_G h1) hG1_sn
      have hrew : b.dot (b.dot (b.imp φ2 (b.mem b.v0 b.v1)) (b.lift b.tl)) (b.plug (b.succT b.hd)) =
          b.imp φ2s (b.mem (b.succT b.v0) b.v1) := by
        simp only [φ2, φ2s, b.imp_dot, b.mem_dot, b.assoc, Basis.v0, Basis.v1, Basis.lift,
          Basis.plug, b.push_dot, b.hd_push, b.tl_push, b.right]
      rwa [hrew] at h2
    have h_ab : V (b.imp G1 (b.imp (b.mem b.v0 b.v1) φ2s)) := by
      have hc := h.imp_comp (h.form_mem b.v0 b.v1) hφ2 hφ2s
      have h1 := h.imp_trans hG1 (h.form_imp _ _ hφ2 hφ2s)
        (h.form_imp _ _ (h.form_imp _ _ (h.form_mem b.v0 b.v1) hφ2)
          (h.form_imp _ _ (h.form_mem b.v0 b.v1) hφ2s)) h_b hc
      exact ctx_mp h hG1 (h.form_imp _ _ (h.form_mem b.v0 b.v1) hφ2)
        (h.form_imp _ _ (h.form_mem b.v0 b.v1) hφ2s) h1 h_a
    have h_abc : V (b.imp G1 (b.imp (b.mem b.v0 b.v1) (b.mem (b.succT b.v0) b.v1))) := by
      have hc := h.imp_comp (h.form_mem b.v0 b.v1) hφ2s (h.form_mem (b.succT b.v0) b.v1)
      have h1 := h.imp_trans hG1 (h.form_imp _ _ hφ2s (h.form_mem (b.succT b.v0) b.v1))
        (h.form_imp _ _ (h.form_imp _ _ (h.form_mem b.v0 b.v1) hφ2s)
          (h.form_imp _ _ (h.form_mem b.v0 b.v1) (h.form_mem (b.succT b.v0) b.v1))) h_c hc
      exact ctx_mp h hG1 (h.form_imp _ _ (h.form_mem b.v0 b.v1) hφ2s)
        (h.form_imp _ _ (h.form_mem b.v0 b.v1) (h.form_mem (b.succT b.v0) b.v1)) h1 h_ab
    have hci := h.conj_intro (h.form_sub hG b.tl) (h.form_isNum b.hd)
    have h1 := h.mp _ _ h_abc (h.imp_comp (h.form_isNum b.hd) hG1
      (h.form_imp _ _ (h.form_mem b.v0 b.v1) (h.form_mem (b.succT b.v0) b.v1)))
    exact h.imp_trans (h.form_sub hG b.tl)
      (h.form_imp _ _ (h.form_isNum b.hd) hG1)
      (h.form_imp _ _ (h.form_isNum b.hd)
        (h.form_imp _ _ (h.form_mem b.v0 b.v1) (h.form_mem (b.succT b.v0) b.v1)))
      hci h1
  have hG_allX : V (b.imp G (b.allN (b.mem b.v0 b.v1))) := by
    have h1 := ctx_mp h hG (h.form_mem b.zeroT b.v0)
      (h.form_imp _ _ (h.form_allN (h.form_imp _ _ (h.form_mem b.v0 b.v1)
        (h.form_mem (b.succT b.v0) b.v1))) (h.form_allN (h.form_mem b.v0 b.v1)))
      (lift_valid h hG (h.form_imp _ _ (h.form_mem b.zeroT b.v0)
        (h.form_imp _ _ (h.form_allN (h.form_imp _ _ (h.form_mem b.v0 b.v1)
          (h.form_mem (b.succT b.v0) b.v1))) (h.form_allN (h.form_mem b.v0 b.v1)))) hind)
      hG_base
    exact ctx_mp h hG
      (h.form_allN (h.form_imp _ _ (h.form_mem b.v0 b.v1) (h.form_mem (b.succT b.v0) b.v1)))
      (h.form_allN (h.form_mem b.v0 b.v1)) h1 hG_step
  have hG_allφ2 : V (b.imp G (b.allN φ2)) :=
    allN_mp h hG (h.form_mem b.v0 b.v1) hφ2
      (h.imp_trans hG hD (h.form_allN (h.form_imp _ _ (h.form_mem b.v0 b.v1) hφ2)) hG_D hD_fwd)
      hG_allX
  have hrewψ : b.allN φ2 = b.dot ψ b.tl := by
    simp only [ψ, φ2, b.allN_dot, Basis.lift]
  rw [hrewψ] at hG_allφ2
  have hci := h.conj_intro hg' hD
  have h1 := h.mp _ _ hG_allφ2 (h.imp_comp hD hG hψ')
  exact h.imp_trans hg' (h.form_imp _ _ hD hG) (h.form_imp _ _ hD hψ') hci h1

/-- Unparameterized formula induction inside `Shallow.Basis.Closed`. -/
theorem formula_induct {φ : U} (hφ : b.Form V φ)
    (hbase : V (b.dot φ (b.plug b.zeroT)))
    (hstep : V (b.allN (b.imp φ (b.dot φ (b.push (b.succT b.hd) b.tl))))) :
    V (b.allN φ) := by
  let top := b.atom (b.ap b.k b.bot) (b.ap b.k b.bot)
  have htopF : b.Form V top := h.form_atom _ _
  have htopV : V top := h.order_in _ _ (b.le_refl _)
  have hi := formula_induct_ctx h htopF hφ
    (lift_valid h htopF (h.form_sub hφ _) hbase)
    (lift_valid h htopF (h.form_allN (h.form_imp _ _ hφ (h.form_sub hφ _))) hstep)
  exact h.mp _ _ htopV hi

/-! ## Canary 1: Ackermann totality from 3 pure 1-step operational equations -/

/-- Apply a pair-taking combinator `ack` to open arguments `a, c`. -/
def ackApp (b : Basis U) (ack a c : U) : U := b.dot ack (b.push a c)

/-- The three 1-step operational equations of Ackermann (zero totality premises). -/
structure AckOp (b : Basis U) (V : U → Prop) (ack : U) : Prop where
  ax1 : V (b.allN (b.eq (ackApp b ack b.zeroT b.v0) (b.succT b.v0)))
  ax2 : V (b.allN (b.eq (ackApp b ack (b.succT b.v0) b.zeroT) (ackApp b ack b.v0 (b.succT b.zeroT))))
  ax3 : V (b.allN (b.allN (b.imp (b.isNum (ackApp b ack (b.succT b.v1) b.v0))
    (b.eq (ackApp b ack (b.succT b.v1) (b.succT b.v0))
      (ackApp b ack b.v1 (ackApp b ack (b.succT b.v1) b.v0))))))

omit h in
private theorem ackApp_dot (ack a c s : U) :
    b.dot (ackApp b ack a c) s = ackApp b ack (b.dot a s) (b.dot c s) := by
  simp only [ackApp, b.assoc, b.push_dot]

private theorem leibniz_isNum {g a c : U} (hg : b.Form V g)
    (heq : V (b.imp g (b.eq c a))) (hc : V (b.imp g (b.isNum c))) :
    V (b.imp g (b.isNum a)) := by
  have hl := h.leibniz_rule (φ := b.isNum b.hd) (a := c) (x := a) (h.form_isNum b.hd)
  simp only [b.isNum_dot, Basis.plug, b.hd_push] at hl
  have h1 := h.imp_trans hg (h.form_eq c a) (h.form_imp _ _ (h.form_isNum c) (h.form_isNum a)) heq hl
  exact ctx_mp h hg (h.form_isNum c) (h.form_isNum a) h1 hc

private theorem eq_symm_ctx {g a c : U} (hg : b.Form V g)
    (heq : V (b.imp g (b.eq a c))) : V (b.imp g (b.eq c a)) := by
  have h1 := h.conj_right (h.form_atom a c) (h.form_atom c a)
  have h2 := h.conj_left (h.form_atom a c) (h.form_atom c a)
  have hc := h.conj_intro (h.form_atom c a) (h.form_atom a c)
  have h3 := h.imp_trans (h.form_eq a c) (h.form_atom c a)
    (h.form_imp _ _ (h.form_atom a c) (h.form_eq c a)) h1 hc
  have hsym := ctx_mp h (h.form_eq a c) (h.form_atom a c) (h.form_eq c a) h3 h2
  exact h.imp_trans hg (h.form_eq a c) (h.form_eq c a) heq hsym

/-- **Canary 1 (`ack_total`):** Any combinator satisfying the 3 operational
1-step Ackermann equations is proved total (`∀N m. ∀N n. isNum (ack m n)`)
purely inside `Shallow.Basis.Closed` via nested `formula_induct`. -/
theorem ack_total {ack : U} (ha : AckOp b V ack) :
    V (b.allN (b.allN (b.isNum (ackApp b ack b.v1 b.v0)))) := by
  let outer := b.allN (b.isNum (ackApp b ack b.v1 b.v0))
  have houter : b.Form V outer := h.form_allN (h.form_isNum _)
  refine formula_induct h houter ?_ ?_
  · have hrew : b.dot outer (b.plug b.zeroT) = b.allN (b.isNum (ackApp b ack b.zeroT b.v0)) := by
      simp only [outer, b.allN_dot, b.isNum_dot, ackApp_dot, Basis.v0, Basis.v1,
        Basis.lift, Basis.plug, b.hd_push, b.assoc, b.tl_push]
      rw [← b.assoc, b.hd_push, b.zeroT_dot]
    rw [hrew]
    refine ctx_gen_allN h (h.form_atom (b.ap b.k b.bot) (b.ap b.k b.bot)) (h.form_isNum _) ?_ |>
      fun d => h.mp _ _ (h.order_in _ _ (b.le_refl _)) d
    have htop := h.form_sub (h.form_atom (b.ap b.k b.bot) (b.ap b.k b.bot)) b.tl
    have hn := h.form_isNum b.hd
    have heq1 : V (b.imp (b.isNum b.hd) (b.eq (ackApp b ack b.zeroT b.v0) (b.succT b.v0))) := by
      have e := allN_inst_closed h hn (h.form_eq _ _) ha.ax1 hn
      simpa only [b.eq_dot, ackApp_dot, b.zeroT_dot, b.succT_dot, Basis.v0, Basis.plug, b.hd_push] using e
    have hsn : V (b.imp (b.isNum b.hd) (b.isNum (b.succT b.v0))) := by
      have e := allN_inst_closed h hn (h.form_isNum _) h.num_succ hn
      simpa only [b.isNum_dot, b.succT_dot, Basis.v0, Basis.plug, b.hd_push] using e
    have hres := leibniz_isNum h hn (eq_symm_ctx h hn heq1) hsn
    exact lift_valid h htop (h.form_imp _ _ hn (h.form_isNum _)) hres
  · have hrew : b.dot outer (b.push (b.succT b.hd) b.tl) =
        b.allN (b.isNum (ackApp b ack (b.succT b.v1) b.v0)) := by
      simp only [outer, b.allN_dot, b.isNum_dot, ackApp_dot, Basis.v0, Basis.v1,
        Basis.lift, b.hd_push, b.assoc, b.tl_push]
      rw [← b.assoc, b.hd_push, b.succT_dot]
    rw [hrew]
    refine ctx_gen_allN h (h.form_atom (b.ap b.k b.bot) (b.ap b.k b.bot))
      (h.form_imp _ _ houter (h.form_allN (h.form_isNum _))) ?_ |>
      fun d => h.mp _ _ (h.order_in _ _ (b.le_refl _)) d
    have htop := h.form_sub (h.form_atom (b.ap b.k b.bot) (b.ap b.k b.bot)) b.tl
    have hn := h.form_isNum b.hd
    let G := b.conj (b.isNum b.hd) outer
    have hG : b.Form V G := h.form_conj hn houter
    have hG_m : V (b.imp G (b.isNum b.hd)) := h.conj_left hn houter
    have hG_ih : V (b.imp G outer) := h.conj_right hn houter
    let inner := b.isNum (ackApp b ack (b.succT b.v1) b.v0)
    have hinner : b.Form V inner := h.form_isNum _
    have hInd : V (b.imp G (b.allN inner)) := by
      refine formula_induct_ctx h hG hinner ?_ ?_
      · have hrew0 : b.dot inner (b.plug b.zeroT) = b.isNum (ackApp b ack (b.succT b.v0) b.zeroT) := by
          simp only [inner, b.isNum_dot, ackApp_dot, b.succT_dot, Basis.v0, Basis.v1,
            Basis.plug, b.hd_push, b.assoc, b.tl_push, b.right]
        rw [hrew0]
        have h1 : V (b.imp G (b.isNum (b.succT b.zeroT))) := by
          have e := allN_inst_closed h hG (h.form_isNum _) h.num_succ
            (lift_valid h hG (h.form_isNum _) h.num_zero)
          simpa only [b.isNum_dot, b.succT_dot, Basis.v0, Basis.plug, b.hd_push] using e
        have hih1 : V (b.imp G (b.isNum (ackApp b ack b.v0 (b.succT b.zeroT)))) := by
          have e := allN_inst h hG (h.form_isNum _) hG_ih h1
          simpa only [b.isNum_dot, ackApp_dot, Basis.v0, Basis.v1, Basis.plug,
            b.hd_push, b.assoc, b.tl_push, b.right] using e
        have heq2 : V (b.imp G (b.eq (ackApp b ack (b.succT b.v0) b.zeroT)
            (ackApp b ack b.v0 (b.succT b.zeroT)))) := by
          have e := allN_inst_closed h hG (h.form_eq _ _) ha.ax2 hG_m
          simpa only [b.eq_dot, ackApp_dot, b.succT_dot, b.zeroT_dot, Basis.v0, Basis.plug, b.hd_push] using e
        exact leibniz_isNum h hG (eq_symm_ctx h hG heq2) hih1
      · have hrews : b.dot inner (b.push (b.succT b.hd) b.tl) =
            b.isNum (ackApp b ack (b.succT b.v1) (b.succT b.v0)) := by
          simp only [inner, b.isNum_dot, ackApp_dot, b.succT_dot, Basis.v0, Basis.v1,
            b.hd_push, b.assoc, b.tl_push]
        rw [hrews]
        refine ctx_gen_allN h hG (h.form_imp _ _ hinner (h.form_isNum _)) ?_
        let G1 := b.conj (b.dot G b.tl) (b.isNum b.hd)
        have hG1 : b.Form V G1 := h.form_conj (h.form_sub hG b.tl) (h.form_isNum b.hd)
        let G2 := b.conj G1 inner
        have hG2 : b.Form V G2 := h.form_conj hG1 hinner
        have hG2_G : V (b.imp G2 (b.dot G b.tl)) :=
          h.imp_trans hG2 hG1 (h.form_sub hG b.tl) (h.conj_left hG1 hinner)
            (h.conj_left (h.form_sub hG b.tl) (h.form_isNum b.hd))
        have hG2_n : V (b.imp G2 (b.isNum b.v0)) :=
          h.imp_trans hG2 hG1 (h.form_isNum b.hd) (h.conj_left hG1 hinner)
            (h.conj_right (h.form_sub hG b.tl) (h.form_isNum b.hd))
        have hG2_m : V (b.imp G2 (b.isNum b.v1)) := by
          have e := h.sub _ b.tl hG_m
          rw [b.imp_dot, b.isNum_dot] at e
          exact h.imp_trans hG2 (h.form_sub hG b.tl) (h.form_isNum b.v1) hG2_G e
        have hG2_inner : V (b.imp G2 inner) := h.conj_right hG1 hinner
        have hG2_outer : V (b.imp G2 (b.allN (b.isNum (ackApp b ack (b.dot b.v1 b.tl) b.v0)))) := by
          have e := h.sub _ b.tl hG_ih
          rw [b.imp_dot, b.allN_dot, b.isNum_dot, ackApp_dot] at e
          have hrew : b.allN (b.isNum (ackApp b ack (b.dot b.v1 (b.lift b.tl)) (b.dot b.v0 (b.lift b.tl)))) =
              b.allN (b.isNum (ackApp b ack (b.dot b.v1 b.tl) b.v0)) := by
            simp only [Basis.v0, Basis.v1, Basis.lift, b.hd_push, b.assoc, b.tl_push]
          rw [hrew] at e
          exact h.imp_trans hG2 (h.form_sub hG b.tl) (h.form_allN (h.form_isNum _)) hG2_G e
        have hG2_nested : V (b.imp G2 (b.isNum (ackApp b ack b.v1 (ackApp b ack (b.succT b.v1) b.v0)))) := by
          have e := allN_inst h hG2 (h.form_isNum _) hG2_outer hG2_inner
          have hrew : b.dot (b.isNum (ackApp b ack (b.dot b.v1 b.tl) b.v0))
              (b.plug (ackApp b ack (b.succT b.v1) b.v0)) =
              b.isNum (ackApp b ack b.v1 (ackApp b ack (b.succT b.v1) b.v0)) := by
            simp only [b.isNum_dot, ackApp_dot, Basis.v0, Basis.v1, Basis.plug,
              b.hd_push, b.assoc, b.tl_push, b.right]
          rwa [hrew] at e
        have hG2_eq3 : V (b.imp G2 (b.eq (ackApp b ack (b.succT b.v1) (b.succT b.v0))
            (ackApp b ack b.v1 (ackApp b ack (b.succT b.v1) b.v0)))) := by
          have h1 : V (b.imp G2 (b.allN (b.dot (b.imp (b.isNum (ackApp b ack (b.succT b.v1) b.v0))
              (b.eq (ackApp b ack (b.succT b.v1) (b.succT b.v0))
                (ackApp b ack b.v1 (ackApp b ack (b.succT b.v1) b.v0)))) (b.lift (b.plug b.v1))))) := by
            have e := allN_inst_closed h hG2 (h.form_allN (h.form_imp _ _ (h.form_isNum _) (h.form_eq _ _)))
              ha.ax3 hG2_m
            rwa [b.allN_dot] at e
          have h2 := allN_inst h hG2 (h.form_sub (h.form_imp _ _ (h.form_isNum _) (h.form_eq _ _)) _) h1 hG2_n
          have hrew : b.dot (b.dot (b.imp (b.isNum (ackApp b ack (b.succT b.v1) b.v0))
              (b.eq (ackApp b ack (b.succT b.v1) (b.succT b.v0))
                (ackApp b ack b.v1 (ackApp b ack (b.succT b.v1) b.v0))))
              (b.lift (b.plug b.v1))) (b.plug b.v0) =
              b.imp inner (b.eq (ackApp b ack (b.succT b.v1) (b.succT b.v0))
                (ackApp b ack b.v1 (ackApp b ack (b.succT b.v1) b.v0))) := by
            simp only [inner, b.imp_dot, b.isNum_dot, b.eq_dot, ackApp_dot, b.succT_dot,
              Basis.v0, Basis.v1, Basis.lift, Basis.plug, b.hd_push, b.assoc, b.tl_push, b.right]
          rw [hrew] at h2
          exact ctx_mp h hG2 hinner (h.form_eq _ _) h2 hG2_inner
        have hG2_res : V (b.imp G2 (b.isNum (ackApp b ack (b.succT b.v1) (b.succT b.v0)))) :=
          leibniz_isNum h hG2 (eq_symm_ctx h hG2 hG2_eq3) hG2_nested
        have hExp1 : V (b.imp G1 (b.imp inner (b.isNum (ackApp b ack (b.succT b.v1) (b.succT b.v0))))) := by
          have hci := h.conj_intro hG1 hinner
          have hc := h.mp _ _ hG2_res (h.imp_comp hinner hG2 (h.form_isNum _))
          exact h.imp_trans hG1 (h.form_imp _ _ hinner hG2) (h.form_imp _ _ hinner (h.form_isNum _)) hci hc
        have hci0 := h.conj_intro (h.form_sub hG b.tl) (h.form_isNum b.hd)
        have hc0 := h.mp _ _ hExp1 (h.imp_comp (h.form_isNum b.hd) hG1
          (h.form_imp _ _ hinner (h.form_isNum _)))
        exact h.imp_trans (h.form_sub hG b.tl)
          (h.form_imp _ _ (h.form_isNum b.hd) hG1)
          (h.form_imp _ _ (h.form_isNum b.hd) (h.form_imp _ _ hinner (h.form_isNum _))) hci0 hc0
    have hci := h.conj_intro hn houter
    have hc := h.mp _ _ hInd (h.imp_comp houter hG (h.form_allN hinner))
    have hfin := h.imp_trans hn (h.form_imp _ _ houter hG)
      (h.form_imp _ _ houter (h.form_allN hinner)) hci hc
    exact lift_valid h htop (h.form_imp _ _ hn (h.form_imp _ _ houter (h.form_allN hinner))) hfin

/-- Instantiate Ackermann totality at any fixed row `m` (given `V (isNum (K m))`). -/
theorem ack_row_total {ack m : U} (ha : AckOp b V ack) (hm : V (b.isNum (b.ap b.k m))) :
    V (b.allN (b.isNum (b.dot (b.dot ack (b.push (b.ap b.k m) b.i)) b.hd))) := by
  let row := b.dot ack (b.push (b.ap b.k m) b.i)
  have htot := ack_total h ha
  have h1 := h.mp _ _ htot (h.inst _ (b.ap b.k m)
    (h.form_imp _ _ (h.form_isNum b.hd) (h.form_allN (h.form_isNum _))))
  rw [b.imp_dot, b.isNum_dot, b.allN_dot, Basis.plug, b.hd_push] at h1
  have h2 := h.mp _ _ hm h1
  have hrew : b.allN (b.dot (b.isNum (ackApp b ack b.v1 b.v0)) (b.lift (b.push (b.ap b.k m) b.i))) =
      b.allN (b.isNum (b.dot row b.hd)) := by
    simp only [row, b.isNum_dot, ackApp_dot, Basis.v0, Basis.v1, Basis.lift,
      b.hd_push, b.assoc, b.tl_push, b.push_dot, b.constant, b.left]
    rfl
  rwa [hrew] at h2

/-- Direct export of Ackermann totality on any numeral row `m` to guarded
`natGuard` order inequalities on `natTest ∘ ackRow` via `nat_out`. -/
theorem ack_row_export {ack m : U} (ha : AckOp b V ack) (hm : V (b.isNum (b.ap b.k m))) :
    let row := b.dot ack (b.push (b.ap b.k m) b.i)
    b.le (b.ap b.natGuard (b.ap b.k b.i)) (b.ap b.natGuard (b.dot b.natTest row)) ∧
    b.le (b.ap b.natGuard (b.dot b.natTest row)) (b.ap b.natGuard (b.ap b.k b.i)) := by
  intro row
  have hrow := ack_row_total h ha hm
  have hge : V (b.allN (b.atom (b.dot (b.ap b.k b.i) b.hd) (b.dot (b.dot b.natTest row) b.hd))) := by
    have h1 := h.imp_trans (h.form_isNum (b.dot row b.hd))
      (h.form_eq (b.dot b.natTest (b.dot row b.hd)) (b.ap b.k b.i))
      (h.form_atom (b.ap b.k b.i) (b.dot b.natTest (b.dot row b.hd)))
      (h.conj_right (h.form_atom _ _) (h.form_eq _ _))
      (h.conj_right (h.form_atom _ _) (h.form_atom _ _))
    have hstep := h.mp _ _ (h.gen _ (h.mp _ _ h1
      (h.imp_comp (h.form_isNum b.hd) (h.form_isNum (b.dot row b.hd))
        (h.form_atom (b.ap b.k b.i) (b.dot b.natTest (b.dot row b.hd))))))
      (h.dist_all _ _ (h.form_imp _ _ (h.form_isNum b.hd) (h.form_isNum (b.dot row b.hd)))
        (h.form_imp _ _ (h.form_isNum b.hd) (h.form_atom (b.ap b.k b.i) (b.dot b.natTest (b.dot row b.hd)))))
    have hres := h.mp _ _ hrow hstep
    simpa only [Basis.allN, b.constant, b.assoc] using hres
  have hle : V (b.allN (b.atom (b.dot (b.dot b.natTest row) b.hd) (b.dot (b.ap b.k b.i) b.hd))) := by
    have h1 := h.imp_trans (h.form_isNum (b.dot row b.hd))
      (h.form_eq (b.dot b.natTest (b.dot row b.hd)) (b.ap b.k b.i))
      (h.form_atom (b.dot b.natTest (b.dot row b.hd)) (b.ap b.k b.i))
      (h.conj_right (h.form_atom _ _) (h.form_eq _ _))
      (h.conj_left (h.form_atom _ _) (h.form_atom _ _))
    have hstep := h.mp _ _ (h.gen _ (h.mp _ _ h1
      (h.imp_comp (h.form_isNum b.hd) (h.form_isNum (b.dot row b.hd))
        (h.form_atom (b.dot b.natTest (b.dot row b.hd)) (b.ap b.k b.i)))))
      (h.dist_all _ _ (h.form_imp _ _ (h.form_isNum b.hd) (h.form_isNum (b.dot row b.hd)))
        (h.form_imp _ _ (h.form_isNum b.hd) (h.form_atom (b.dot b.natTest (b.dot row b.hd)) (b.ap b.k b.i))))
    have hres := h.mp _ _ hrow hstep
    simpa only [Basis.allN, b.constant, b.assoc] using hres
  exact ⟨h.nat_out _ _ hge, h.nat_out _ _ hle⟩

/-! ## Canary 2: Direct unbounded search export (zero extra predicates or rules) -/

/-- Purely inside `Shallow.Basis.Closed`, any range inclusion `∀N n. ∃N m. f n = g m`
exports directly to guarded `natGuard` termination `G (K I) ≤ G searchProg`
using only `nat_out` and `leibniz` (zero extra predicates or export rules). -/
theorem search_export {eqC f g searchProg : U}
    (h_eq_refl : V (b.allN (b.eq (b.bin eqC b.v0 b.v0) (b.ap b.k b.i))))
    (h_hit : V (b.allN (b.allN (b.atom (b.bin eqC (b.dot f b.v1) (b.dot g b.v0)) (b.dot searchProg b.v1)))))
    (h_tot : V (b.allN (b.isNum (b.dot f b.v0))))
    (h_range : V (b.allN (b.neg (b.allN (b.neg (b.eq (b.dot f b.v1) (b.dot g b.v0))))))) :
    b.le (b.ap b.natGuard (b.ap b.k b.i)) (b.ap b.natGuard searchProg) := by
  apply h.nat_out
  let goal := b.atom (b.dot (b.ap b.k b.i) b.hd) (b.dot searchProg b.hd)
  have hgoal : b.Form V goal := h.form_atom _ _
  refine ctx_gen_allN h (h.form_atom (b.ap b.k b.bot) (b.ap b.k b.bot)) hgoal ?_ |>
    fun d => h.mp _ _ (h.order_in _ _ (b.le_refl _)) d
  have htop := h.form_sub (h.form_atom (b.ap b.k b.bot) (b.ap b.k b.bot)) b.tl
  have hn := h.form_isNum b.hd
  have h_ex : V (b.imp (b.isNum b.hd)
      (b.neg (b.allN (b.neg (b.eq (b.dot f b.v1) (b.dot g b.v0)))))) := by
    have e := allN_inst_closed h hn (h.form_neg (h.form_allN (h.form_neg (h.form_eq _ _)))) h_range hn
    have hrew : b.dot (b.neg (b.allN (b.neg (b.eq (b.dot f b.v1) (b.dot g b.v0))))) (b.plug b.hd) =
        b.neg (b.allN (b.neg (b.eq (b.dot f b.v1) (b.dot g b.v0)))) := by
      simp only [b.neg_dot, b.allN_dot, b.eq_dot, b.assoc, Basis.v0, Basis.v1,
        Basis.lift, Basis.plug, b.hd_push, b.tl_push]
      rw [← b.assoc b.hd, b.hd_push]
    rwa [hrew] at e
  -- Eliminate `∃N m. f n = g m` into `goal`:
  have hres : V (b.imp (b.isNum b.hd) goal) := by
    refine existsN_elim h hn (h.form_eq (b.dot f b.v1) (b.dot g b.v0)) hgoal h_ex ?_
    -- Env `⟨m, ⟨n, e⟩⟩`; work under `G1 := conj (isNum v1) (isNum v0)` and `G2 := conj G1 (f n = g m)`:
    let G1 := b.conj (b.dot (b.isNum b.hd) b.tl) (b.isNum b.hd)
    have hG1 : b.Form V G1 := h.form_conj (h.form_sub hn b.tl) hn
    let eqfg := b.eq (b.dot f b.v1) (b.dot g b.v0)
    have heqfg : b.Form V eqfg := h.form_eq _ _
    let G2 := b.conj G1 eqfg
    have hG2 : b.Form V G2 := h.form_conj hG1 heqfg
    have hG2_n : V (b.imp G2 (b.isNum b.v1)) := by
      have e := h.imp_trans hG2 hG1 (h.form_sub hn b.tl) (h.conj_left hG1 heqfg)
        (h.conj_left (h.form_sub hn b.tl) hn)
      rwa [b.isNum_dot] at e
    have hG2_m : V (b.imp G2 (b.isNum b.v0)) :=
      h.imp_trans hG2 hG1 hn (h.conj_left hG1 heqfg) (h.conj_right (h.form_sub hn b.tl) hn)
    have hG2_eq : V (b.imp G2 eqfg) := h.conj_right hG1 heqfg
    have hG2_fn : V (b.imp G2 (b.isNum (b.dot f b.v1))) := by
      have e := allN_inst_closed h hG2 (h.form_isNum _) h_tot hG2_n
      simpa only [b.isNum_dot, b.assoc, Basis.v0, Basis.plug, b.hd_push] using e
    -- 1. `G2 → eqC (f n) (f n) = I`
    have hG2_eqff : V (b.imp G2 (b.eq (b.bin eqC (b.dot f b.v1) (b.dot f b.v1)) (b.ap b.k b.i))) := by
      have e := allN_inst_closed h hG2 (h.form_eq _ _) h_eq_refl hG2_fn
      simpa only [b.eq_dot, b.bin_dot, b.constant, Basis.v0, Basis.plug, b.hd_push] using e
    -- 2. `G2 → eqC (f n) (g m) ≤ searchProg n`
    have hG2_hit : V (b.imp G2 (b.atom (b.bin eqC (b.dot f b.v1) (b.dot g b.v0)) (b.dot searchProg b.v1))) := by
      have h1 : V (b.imp G2 (b.allN (b.dot (b.atom (b.bin eqC (b.dot f b.v1) (b.dot g b.v0))
          (b.dot searchProg b.v1)) (b.lift (b.plug b.v1))))) := by
        have e := allN_inst_closed h hG2 (h.form_allN (h.form_atom _ _)) h_hit hG2_n
        rwa [b.allN_dot] at e
      have h2 := allN_inst h hG2 (h.form_sub (h.form_atom _ _) _) h1 hG2_m
      have hrew : b.dot (b.dot (b.atom (b.bin eqC (b.dot f b.v1) (b.dot g b.v0))
          (b.dot searchProg b.v1)) (b.lift (b.plug b.v1))) (b.plug b.v0) =
          b.atom (b.bin eqC (b.dot f b.v1) (b.dot g b.v0)) (b.dot searchProg b.v1) := by
        simp only [b.atom_dot, b.bin_dot, b.assoc, Basis.v0, Basis.v1, Basis.lift, Basis.plug,
          b.hd_push, b.tl_push, b.right]
      rwa [hrew] at h2
    -- 3. Rewrite `g m` to `f n` via `leibniz`: `G2 → eqC (f n) (f n) ≤ searchProg n`
    have hG2_hit2 : V (b.imp G2 (b.atom (b.bin eqC (b.dot f b.v1) (b.dot f b.v1)) (b.dot searchProg b.v1))) := by
      let φ := b.atom (b.bin eqC (b.dot (b.dot f b.v1) b.tl) b.hd) (b.dot (b.dot searchProg b.v1) b.tl)
      have hl := h.leibniz_rule (φ := φ) (a := b.dot g b.v0) (x := b.dot f b.v1) (h.form_atom _ _)
      have hrew : b.imp (b.eq (b.dot g b.v0) (b.dot f b.v1))
          (b.imp (b.dot φ (b.plug (b.dot g b.v0))) (b.dot φ (b.plug (b.dot f b.v1)))) =
          b.imp (b.eq (b.dot g b.v0) (b.dot f b.v1))
            (b.imp (b.atom (b.bin eqC (b.dot f b.v1) (b.dot g b.v0)) (b.dot searchProg b.v1))
              (b.atom (b.bin eqC (b.dot f b.v1) (b.dot f b.v1)) (b.dot searchProg b.v1))) := by
        simp only [φ, b.atom_dot, b.bin_dot, b.assoc, Basis.plug, b.hd_push, b.tl_push, b.right]
      rw [hrew] at hl
      have h1 := h.imp_trans hG2 (h.form_eq _ _)
        (h.form_imp _ _ (h.form_atom _ _) (h.form_atom _ _)) (eq_symm_ctx h hG2 hG2_eq) hl
      exact ctx_mp h hG2 (h.form_atom _ _) (h.form_atom _ _) h1 hG2_hit
    -- 4. Rewrite `eqC (f n) (f n)` to `K I` via `leibniz`: `G2 → K I ≤ searchProg n` (= `goal[tl]`)!
    have hG2_goal : V (b.imp G2 (b.dot goal b.tl)) := by
      let φ := b.atom b.hd (b.dot (b.dot searchProg b.v1) b.tl)
      have hl := h.leibniz_rule (φ := φ) (a := b.bin eqC (b.dot f b.v1) (b.dot f b.v1))
        (x := b.ap b.k b.i) (h.form_atom _ _)
      have hrew : b.imp (b.eq (b.bin eqC (b.dot f b.v1) (b.dot f b.v1)) (b.ap b.k b.i))
          (b.imp (b.dot φ (b.plug (b.bin eqC (b.dot f b.v1) (b.dot f b.v1))))
            (b.dot φ (b.plug (b.ap b.k b.i)))) =
          b.imp (b.eq (b.bin eqC (b.dot f b.v1) (b.dot f b.v1)) (b.ap b.k b.i))
            (b.imp (b.atom (b.bin eqC (b.dot f b.v1) (b.dot f b.v1)) (b.dot searchProg b.v1))
              (b.dot goal b.tl)) := by
        simp only [φ, goal, Basis.v1, b.atom_dot, b.assoc, b.constant, Basis.plug,
          b.hd_push, b.tl_push, b.right]
      rw [hrew] at hl
      have h1 := h.imp_trans hG2 (h.form_eq _ _)
        (h.form_imp _ _ (h.form_atom _ _) (h.form_sub hgoal b.tl)) hG2_eqff hl
      exact ctx_mp h hG2 (h.form_atom _ _) (h.form_sub hgoal b.tl) h1 hG2_hit2
    -- Export `eqfg` and `isNum hd` from `G2`:
    have hExp1 : V (b.imp G1 (b.imp eqfg (b.dot goal b.tl))) := by
      have hci := h.conj_intro hG1 heqfg
      have hc := h.mp _ _ hG2_goal (h.imp_comp heqfg hG2 (h.form_sub hgoal b.tl))
      exact h.imp_trans hG1 (h.form_imp _ _ heqfg hG2) (h.form_imp _ _ heqfg (h.form_sub hgoal b.tl)) hci hc
    have hci0 := h.conj_intro (h.form_sub hn b.tl) hn
    have hc0 := h.mp _ _ hExp1 (h.imp_comp hn hG1 (h.form_imp _ _ heqfg (h.form_sub hgoal b.tl)))
    exact h.imp_trans (h.form_sub hn b.tl) (h.form_imp _ _ hn hG1)
      (h.form_imp _ _ hn (h.form_imp _ _ heqfg (h.form_sub hgoal b.tl))) hci0 hc0
  exact lift_valid h htop (h.form_imp _ _ hn hgoal) hres

/-- Any total unary function `f` automatically satisfies `∀N n. ∃N m. f n = m`
inside `Shallow.Basis.Closed`, hence exports unbounded search over `I`. -/
theorem total_range_id {f : U} (hf : V (b.allN (b.isNum (b.dot f b.v0)))) :
    V (b.allN (b.neg (b.allN (b.neg (b.eq (b.dot f b.v1) (b.dot b.i b.v0)))))) := by
  refine ctx_gen_allN h (h.form_atom (b.ap b.k b.bot) (b.ap b.k b.bot))
    (h.form_neg (h.form_allN (h.form_neg (h.form_eq _ _)))) ?_ |>
    fun d => h.mp _ _ (h.order_in _ _ (b.le_refl _)) d
  have htop := h.form_sub (h.form_atom (b.ap b.k b.bot) (b.ap b.k b.bot)) b.tl
  have hn := h.form_isNum b.hd
  have hfn : V (b.imp (b.isNum b.hd) (b.isNum (b.dot f b.hd))) := by
    have e := allN_inst_closed h hn (h.form_isNum _) hf hn
    simpa only [b.isNum_dot, b.assoc, Basis.v0, Basis.plug, b.hd_push] using e
  -- From `∀N m. ¬(f n = m)`, instantiate at `m := f n` to get `¬(f n = f n)`, contradicting `f n = f n`!
  let allNeg := b.allN (b.neg (b.eq (b.dot f b.v1) (b.dot b.i b.v0)))
  have hallNeg : b.Form V allNeg := h.form_allN (h.form_neg (h.form_eq _ _))
  have hinst : V (b.imp allNeg (b.imp (b.isNum (b.dot f b.hd)) (b.neg (b.eq (b.dot f b.hd) (b.dot f b.hd))))) := by
    have e := h.inst (b.imp (b.isNum b.hd) (b.neg (b.eq (b.dot f b.v1) (b.dot b.i b.v0))))
      (b.dot f b.hd) (h.form_imp _ _ hn (h.form_neg (h.form_eq _ _)))
    have hrew : b.dot (b.imp (b.isNum b.hd) (b.neg (b.eq (b.dot f b.v1) (b.dot b.i b.v0))))
        (b.plug (b.dot f b.hd)) =
        b.imp (b.isNum (b.dot f b.hd)) (b.neg (b.eq (b.dot f b.hd) (b.dot f b.hd))) := by
      simp only [b.imp_dot, b.isNum_dot, b.neg_dot, b.eq_dot, b.assoc, Basis.v0, Basis.v1,
        Basis.plug, b.hd_push, b.tl_push, b.right, b.left]
    rwa [hrew] at e
  have hflip := h.mp _ _ hinst (h.imp_flip hallNeg (h.form_isNum _) (h.form_neg (h.form_eq _ _)))
  have h1 := h.imp_trans hn (h.form_isNum _)
    (h.form_imp _ _ hallNeg (h.form_neg (h.form_eq (b.dot f b.hd) (b.dot f b.hd)))) hfn hflip
  have hrefl : V (b.eq (b.dot f b.hd) (b.dot f b.hd)) := by
    have ha := h.order_in (b.dot f b.hd) (b.dot f b.hd) (b.le_refl _)
    exact h.mp _ _ ha (h.mp _ _ ha (h.conj_intro (h.form_atom _ _) (h.form_atom _ _)))
  have hcontra : V (b.imp (b.neg (b.eq (b.dot f b.hd) (b.dot f b.hd))) b.fls) :=
    h.mp _ _ hrefl (h.mp _ _ (h.form_neg (h.form_eq _ _))
      (h.imp_flip (h.form_neg (h.form_eq _ _)) (h.form_eq _ _) h.form_fls))
  have hcomp := h.mp _ _ hcontra (h.imp_comp hallNeg (h.form_neg (h.form_eq _ _)) h.form_fls)
  have hres := h.imp_trans hn (h.form_imp _ _ hallNeg (h.form_neg (h.form_eq _ _)))
    (h.form_neg hallNeg) h1 hcomp
  exact lift_valid h htop (h.form_imp _ _ hn (h.form_neg hallNeg)) hres

end Canaries

/-! ## Concrete `Completion` validation for `Restricted.ackFix` and `Orbit.search` -/

open PartrecCompiler (num eqC eq_num)
open Restricted

local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "R" => embed (Algebra.denote Term.inr)

private theorem ackFix_unfold_pair (m n : ℕ) :
    app ackFix (embed (Algebra.pair (num m) (num n))) =
      app (app (embed ackStep) (embed (Algebra.pair (num m) (num n))))
        (table natLexFilter ackFix (embed (Algebra.pair (num m) (num n)))) := by
  have hd := classifies_testOn (TestingLogic.Testable.prod TestingLogic.Testable.nat TestingLogic.Testable.nat)
  have hpair : (TestingLogic.Testable.prod TestingLogic.Testable.nat TestingLogic.Testable.nat).encode (m, n) =
      Algebra.pair (num m) (num n) := by
    change Algebra.pair (TestingLogic.Testable.numeral m) (TestingLogic.Testable.numeral n) =
      Algebra.pair (num m) (num n)
    rw [Reach.numeral_eq, Reach.numeral_eq]
  unfold ackFix
  conv_lhs => rw [unfold_fix]
  rw [op_apply]
  have hg := hd.guard_apply_encode (embed ackStep) (x := (m, n)) trivial
  rw [hpair] at hg
  rw [hg]

private theorem ackLex_step (a' b' a b : ℕ)
    (h : lexRel (fun i n : ℕ => n = i + 1) (fun i n : ℕ => n = i + 1) (a', b') (a, b)) :
    app (app natLexFilter (embed (Algebra.pair (num a') (num b'))))
      (embed (Algebra.pair (num a) (num b))) = I := by
  have hpair (x y : ℕ) :
      (TestingLogic.Testable.prod TestingLogic.Testable.nat TestingLogic.Testable.nat).encode (x, y) =
      Algebra.pair (num x) (num y) := by
    change Algebra.pair (TestingLogic.Testable.numeral x) (TestingLogic.Testable.numeral y) =
      Algebra.pair (num x) (num y)
    rw [Reach.numeral_eq, Reach.numeral_eq]
  have hr := filterRel_encode representsRel_natLex (a', b') (a, b)
  rw [ite_eq_left h, hpair, hpair] at hr
  exact hr

private theorem ackApp_at (ack a c e : Completion) :
    app (ackApp concrete ack a c) e = app ack (pair (app a e) (app c e)) := by
  change app (comp ack (concrete.push a c)) e = _
  rw [comp_apply, push_at]

private theorem pair_num_eq (m n : ℕ) :
    pair (embed (num m)) (embed (num n)) = embed (Algebra.pair (num m) (num n)) := by
  rw [pair, app_embed, app_embed]; rfl

/-- Pure 1-step operational validation of `AckOp` for `Restricted.ackFix`
(zero `Acc` induction, zero totality premises). -/
theorem ackFix_op_valid : AckOp concrete Valid ackFix := by
  constructor
  -- ax1: ackFix (0, n) = n + 1
  · intro e
    refine ⟨∀ n : ℕ, app ackFix (pair (embed (num 0)) (embed (num n))) = app R (embed (num n)), ?_,
      fun n => ?_⟩
    · refine decodes_allN (P := fun u => app ackFix (pair (embed (num 0)) u) = app R u) fun u => ?_
      have he := decodes_eq (ackApp concrete ackFix concrete.zeroT concrete.v0)
        (concrete.succT concrete.v0) (pair u e)
      rwa [ackApp_at, zeroT_at, v0_at, succT_at, v0_at] at he
    · rw [pair_num_eq, ackFix_unfold_pair, ackStep_zero, app_embed]; rfl
  -- ax2: ackFix (m + 1, 0) = ackFix (m, 1)
  · intro e
    refine ⟨∀ m : ℕ, app ackFix (pair (app R (embed (num m))) (embed (num 0))) =
        app ackFix (pair (embed (num m)) (app R (embed (num 0)))), ?_, fun m => ?_⟩
    · refine decodes_allN (P := fun u => app ackFix (pair (app R u) (embed (num 0))) =
          app ackFix (pair u (app R (embed (num 0))))) fun u => ?_
      have he := decodes_eq (ackApp concrete ackFix (concrete.succT concrete.v0) concrete.zeroT)
        (ackApp concrete ackFix concrete.v0 (concrete.succT concrete.zeroT)) (pair u e)
      rwa [ackApp_at, ackApp_at, succT_at, succT_at, zeroT_at, v0_at] at he
    · have hr0 : app R (embed (num 0)) = embed (num 1) := by rw [app_embed]; rfl
      have hrm : app R (embed (num m)) = embed (num (m + 1)) := by rw [app_embed]; rfl
      rw [hr0, hrm, pair_num_eq, pair_num_eq, ackFix_unfold_pair, ackStep_succ_zero,
        table_apply, ackLex_step m 1 (m + 1) 0 (.inl rfl), identity_apply]
  -- ax3: isNum (ackFix (m + 1, n)) → ackFix (m + 1, n + 1) = ackFix (m, ackFix (m + 1, n))
  · intro e
    refine ⟨∀ m n : ℕ,
        Cut.number (app ackFix (pair (app R (embed (num m))) (embed (num n)))) →
        app ackFix (pair (app R (embed (num m))) (app R (embed (num n)))) =
        app ackFix (pair (embed (num m)) (app ackFix (pair (app R (embed (num m))) (embed (num n))))),
      ?_, fun m n hnum => ?_⟩
    · refine decodes_allN (P := fun x => ∀ n : ℕ,
          Cut.number (app ackFix (pair (app R x) (embed (num n)))) →
          app ackFix (pair (app R x) (app R (embed (num n)))) =
          app ackFix (pair x (app ackFix (pair (app R x) (embed (num n)))))) fun x =>
        decodes_allN (P := fun y =>
          Cut.number (app ackFix (pair (app R x) y)) →
          app ackFix (pair (app R x) (app R y)) =
          app ackFix (pair x (app ackFix (pair (app R x) y)))) fun y => ?_
      rw [imp_at]
      have hn := decodes_isNum (ackApp concrete ackFix (concrete.succT concrete.v1) concrete.v0)
        (pair y (pair x e))
      have he := decodes_eq
        (ackApp concrete ackFix (concrete.succT concrete.v1) (concrete.succT concrete.v0))
        (ackApp concrete ackFix concrete.v1 (ackApp concrete ackFix (concrete.succT concrete.v1) concrete.v0))
        (pair y (pair x e))
      rw [ackApp_at, succT_at, v1_at, v0_at] at hn
      rw [ackApp_at, ackApp_at, ackApp_at, succT_at, succT_at, v1_at, v0_at] at he
      exact .imp hn he
    · have hrm : app R (embed (num m)) = embed (num (m + 1)) := by rw [app_embed]; rfl
      have hrn : app R (embed (num n)) = embed (num (n + 1)) := by rw [app_embed]; rfl
      rw [hrm, pair_num_eq] at hnum
      rw [hrm, hrn, pair_num_eq]
      obtain ⟨k, hk⟩ := (Cut.number_iff _).mp hnum
      rw [pair_num_eq, ackFix_unfold_pair, ackStep_succ_succ]
      have htab1 : app (table natLexFilter ackFix (embed (Algebra.pair (num (m + 1)) (num (n + 1)))))
          (embed (Algebra.pair (num (m + 1)) (num n))) = embed (num k) := by
        rw [table_apply, ackLex_step (m + 1) n (m + 1) (n + 1) (.inr ⟨rfl, rfl⟩), identity_apply]
        exact hk
      rw [htab1, hk, pair_num_eq, table_apply,
        ackLex_step m k (m + 1) (n + 1) (.inl rfl), identity_apply]

/-- Row `m` of `Restricted.ackFix` as a unary SKJ combinator on Scott numerals. -/
noncomputable def ackRow (m : ℕ) : Completion :=
  concrete.dot ackFix (concrete.push (app K (embed (num m))) I)

private theorem isNum_const (m : ℕ) : Valid (concrete.isNum (app K (embed (num m)))) := by
  intro e
  refine ⟨Cut.number (embed (num m)), ?_, (Cut.number_iff _).mpr ⟨m, rfl⟩⟩
  have h := decodes_isNum (app K (embed (num m))) e
  rwa [k_apply] at h

/-- **Canary 1 (guarded SKJA export):** For every `m : ℕ`, Ackermann totality
proved inside `Shallow.Basis.Closed` exports directly via `nat_out` to the
exact guarded combinator equation `G (natTest ∘ ackRow m) = G (K I)`. -/
theorem ackFix_row_guard (m : ℕ) :
    app (embed Completion.natGuard) (comp (embed DiscreteTestable.nat.test) (ackRow m)) =
      app (embed Completion.natGuard) (app K I) := by
  obtain ⟨h1, h2⟩ := ack_row_export checked ackFix_op_valid (isNum_const m)
  exact le_antisymm h2 h1

/-- **Canary 1 (pointwise totality):** `Restricted.ackFix` evaluates to a
finite Scott numeral on every pair `(num m, num n)`, derived from
`ack_total checked ackFix_op_valid` with zero Lean `Acc` induction. -/
theorem ackFix_total_from_shallow (m n : ℕ) :
    ∃ k : ℕ, app ackFix (embed (Algebra.pair (num m) (num n))) = embed (num k) := by
  have htot := ack_total checked ackFix_op_valid
  obtain ⟨P, hP, hp⟩ := htot BOT
  have hd : Decodes (app (concrete.allN (concrete.allN (concrete.isNum
      (ackApp concrete ackFix concrete.v1 concrete.v0)))) BOT)
      (∀ m n : ℕ, Cut.number (app ackFix (pair (embed (num m)) (embed (num n))))) := by
    refine decodes_allN (P := fun x => ∀ n : ℕ, Cut.number (app ackFix (pair x (embed (num n)))))
      fun x => decodes_allN (P := fun y => Cut.number (app ackFix (pair x y))) fun y => ?_
    have hn := decodes_isNum (ackApp concrete ackFix concrete.v1 concrete.v0) (pair y (pair x BOT))
    rwa [ackApp_at, v1_at, v0_at] at hn
  have hnum := ((Decodes.unique hd hP) ▸ hp) m n
  rw [pair_num_eq] at hnum
  exact (Cut.number_iff _).mp hnum

/-! ## Concrete unbounded Scott-numeral search and Ackermann search canary -/

/-- Unbounded Scott-numeral search checking `∃ m, f x = g (num m)` via
`Orbit.search INR`: evaluates to `⋁ m, eqC (f x) (g (num m))`. -/
noncomputable def natRangeCheck (f g : Completion) : Completion :=
  comp (app (app (embed (Algebra.denote Term.c)) I) (embed (num 0)))
    (comp (app (embed (Algebra.denote Term.closure)) (Orbit.shift R))
      (comp (Orbit.shift g) (comp (embed eqC) f)))

theorem natRangeCheck_at (f g x : Completion) :
    app (natRangeCheck f g) x =
      ⨆ m : ℕ, app (app (embed eqC) (app f x)) (app g (embed (num m))) := by
  rw [natRangeCheck, comp_apply, tran_apply, identity_apply, comp_apply]
  rw [← Orbit.search, Orbit.search_at R _ (fun m => embed (num m)) (fun m => by rw [app_embed]; rfl)]
  simp only [comp_apply, Orbit.shift_at]

/-- **Canary 2 (end-to-end recursive search termination):** Using only
`Shallow.Basis.Closed` (zero `OpenBasis`, zero second predicate, zero extra
export rules), Ackermann totality exports termination of the unbounded Scott
closure search `natRangeCheck (ackRow m) I` to `G (natRangeCheck (ackRow m) I) = G (K I)`. -/
theorem ackFix_search_terminates (m : ℕ) :
    app (embed Completion.natGuard) (natRangeCheck (ackRow m) I) =
      app (embed Completion.natGuard) (app K I) := by
  have heq_refl : Valid (concrete.allN (concrete.eq (concrete.bin (embed eqC) concrete.v0 concrete.v0)
      (app K I))) := by
    intro e
    refine ⟨∀ n : ℕ, app (app (embed eqC) (embed (num n))) (embed (num n)) = I, ?_, fun n => by
      rw [app_embed, app_embed, eq_num, ite_eq_left rfl]⟩
    refine decodes_allN (P := fun u => app (app (embed eqC) u) u = I) fun u => ?_
    have he := decodes_eq (concrete.bin (embed eqC) concrete.v0 concrete.v0) (app K I) (pair u e)
    have h1 : app (concrete.bin (embed eqC) concrete.v0 concrete.v0) (pair u e) =
        app (app (embed eqC) u) u := by
      change app (app (app (embed (Algebra.denote Term.s)) (comp (embed eqC) concrete.v0)) concrete.v0) _ = _
      rw [subs_apply, comp_apply, v0_at]
    rwa [h1, k_apply] at he
  have hhit : Valid (concrete.allN (concrete.allN (concrete.atom
      (concrete.bin (embed eqC) (comp (ackRow m) concrete.v1) (comp I concrete.v0))
      (comp (natRangeCheck (ackRow m) I) concrete.v1)))) := by
    intro e
    refine ⟨∀ k j : ℕ, app (app (embed eqC) (app (ackRow m) (embed (num k)))) (app I (embed (num j))) ≤
        app (natRangeCheck (ackRow m) I) (embed (num k)), ?_, fun k j => ?_⟩
    · refine decodes_allN (P := fun x => ∀ j : ℕ,
          app (app (embed eqC) (app (ackRow m) x)) (app I (embed (num j))) ≤
          app (natRangeCheck (ackRow m) I) x) fun x =>
        decodes_allN (P := fun y => app (app (embed eqC) (app (ackRow m) x)) (app I y) ≤
          app (natRangeCheck (ackRow m) I) x) fun y => ?_
      rw [atom_at]
      have h1 : app (concrete.bin (embed eqC) (comp (ackRow m) concrete.v1) (comp I concrete.v0))
          (pair y (pair x e)) = app (app (embed eqC) (app (ackRow m) x)) (app I y) := by
        change app (app (app (embed (Algebra.denote Term.s))
          (comp (embed eqC) (comp (ackRow m) concrete.v1))) (comp I concrete.v0)) (pair y (pair x e)) = _
        rw [subs_apply, comp_apply, comp_apply, comp_apply, v1_at, v0_at]
      have h2 : app (comp (natRangeCheck (ackRow m) I) concrete.v1) (pair y (pair x e)) =
          app (natRangeCheck (ackRow m) I) x := by
        rw [comp_apply, v1_at]
      rw [h1, h2]
      exact .atom _ _
    · rw [natRangeCheck_at]
      exact le_iSup (fun i : ℕ => app (app (embed eqC) (app (ackRow m) (embed (num k))))
        (app I (embed (num i)))) j
  have hrow : Valid (concrete.allN (concrete.isNum (comp (ackRow m) concrete.v0))) :=
    ack_row_total checked ackFix_op_valid (isNum_const m)
  have hrange := total_range_id checked hrow
  have hge : app (embed Completion.natGuard) (app K I) ≤
      app (embed Completion.natGuard) (natRangeCheck (ackRow m) I) :=
    search_export checked heq_refl hhit hrow hrange
  have hle : app (embed Completion.natGuard) (natRangeCheck (ackRow m) I) ≤
      app (embed Completion.natGuard) (app K I) := by
    rw [natGuard_le]
    intro k
    rw [natRangeCheck_at, k_apply]
    obtain ⟨v, hv⟩ := ackFix_total_from_shallow m k
    have hrow_k : app (ackRow m) (embed (num k)) = embed (num v) := by
      change app (comp ackFix (concrete.push (app K (embed (num m))) I)) (embed (num k)) = _
      rw [comp_apply, push_at, k_apply, identity_apply, pair_num_eq]
      exact hv
    refine iSup_le fun j => ?_
    rw [hrow_k, identity_apply, app_embed, app_embed, eq_num]
    split_ifs
    · exact le_rfl
    · exact embed_bot_le _
  exact le_antisymm hle hge

end Hstar.Observation.Completion.Shallow
