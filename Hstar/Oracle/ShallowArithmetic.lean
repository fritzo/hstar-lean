module

public import Hstar.Oracle.ShallowLogic
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.KernelPower

/-! # Full second-order arithmetic and direct combinator export in `Shallow.Basis.Closed`

Interprets every finite derivation `d : Hstar.Power.Deriv .full q` (full
classical second-order arithmetic with unrestricted comprehension and set
induction) directly into any `Shallow.Basis.Closed` predicate using one unary
predicate, zero syntax tags, and at most two free variables per rule.

Numerical terms translate directly to executable SKJ combinators (`num 0`,
`INR`, `addC`, `mulC`), set variables translate directly to completed values
(`Kernel.extent`), and any derived universal arithmetic equation exports
directly to a guarded combinator equality `G (prog a) = G (prog c)` via
`nat_out` with zero auxiliary predicates.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Shallow

open Hstar.Power
open Hstar.Power.Base
open Basis (concrete Valid Decodes checked push_at hd_pair tl_pair imp_at all_at
  form_iff decodes_fls decodes_conj decodes_eq decodes_mem decodes_allN)

/-! ## Shallow translation of terms, contexts, and predicates -/

def proj {U : Type} {domain : Option U} (b : Basis U domain) : {Γ : Ctx} → {s : Base} → Var Γ s → U
  | _, _, .here => b.hd
  | _, _, .there i => b.dot (proj b i) b.tl

def transNum {U : Type} {domain : Option U} (b : Basis U domain) : {Γ : Ctx} → Power.Term Γ num → U
  | _, .var i => proj b i
  | _, .zero => b.zeroT
  | _, .succ a => b.succT (transNum b a)
  | _, .add a c => b.addT (transNum b a) (transNum b c)
  | _, .mul a c => b.mulT (transNum b a) (transNum b c)

def transPred {U : Type} {domain : Option U} (b : Basis U domain) : {Γ : Ctx} → Pred Γ → U
  | _, .eq a c => b.eq (transNum b a) (transNum b c)
  | _, .mem a (.var i) => b.mem (transNum b a) (proj b i)
  | _, .mem a (.name p) => b.dot (transPred b p) (b.plug (transNum b a))
  | _, .bot => b.fls
  | _, .meet p q => b.conj (transPred b p) (transPred b q)
  | _, .imp p q => b.imp (transPred b p) (transPred b q)
  | _, .all num p => b.allN (transPred b p)
  | _, .all sets p => b.all (transPred b p)

/-- Conjunction of `isNum` guards for all number variables in context `Γ`.
Set variables need no guard because every completed element names a set. -/
def ctxGuard {U : Type} {domain : Option U} (b : Basis U domain) : Ctx → U
  | [] => b.atom (b.ap b.k b.bot) (b.ap b.k b.bot)
  | num :: Γ => b.conj (b.isNum b.hd) (b.dot (ctxGuard b Γ) b.tl)
  | sets :: Γ => b.dot (ctxGuard b Γ) b.tl

/-- Direct unary program compiled from a one-variable numerical term. -/
def prog {U : Type} {domain : Option U} (b : Basis U domain) : Power.Term [num] num → U
  | .var .here => b.i
  | .zero => b.zeroT
  | .succ a => b.succT (prog b a)
  | .add a c => b.addT (prog b a) (prog b c)
  | .mul a c => b.mulT (prog b a) (prog b c)

theorem prog_dot_hd {U : Type} {domain : Option U} (b : Basis U domain) :
    (a : Power.Term [num] num) → b.dot (prog b a) b.hd = transNum b a
  | .var .here => by simp only [prog, transNum, proj, b.left]
  | .zero => by simp only [prog, transNum, b.zeroT_dot]
  | .succ a => by simp only [prog, transNum, b.succT_dot, prog_dot_hd b a]
  | .add a c => by simp only [prog, transNum, b.addT_dot, prog_dot_hd b a, prog_dot_hd b c]
  | .mul a c => by simp only [prog, transNum, b.mulT_dot, prog_dot_hd b a, prog_dot_hd b c]

/-! ## Substitution lemmas (no choice needed) -/

/-- `s` realizes the renaming/value substitution `σ` on all variables of `Γ`. -/
def MatchesSub {U : Type} {domain : Option U} (b : Basis U domain) {Γ Δ : Ctx} (σ : Sub Γ Δ) (s : U) : Prop :=
  (∀ i : Var Γ num, b.dot (proj b i) s = transNum b (σ i)) ∧
  (∀ i : Var Γ sets, ∃ j : Var Δ sets, σ i = .var j ∧ b.dot (proj b i) s = proj b j)

def MatchesRen {U : Type} {domain : Option U} (b : Basis U domain) {Γ Δ : Ctx} (r : Ren Γ Δ) (s : U) : Prop :=
  ∀ {t} (i : Var Γ t), b.dot (proj b i) s = proj b (r i)

theorem MatchesRen.lift {U : Type} {domain : Option U} {b : Basis U domain} {Γ Δ : Ctx} {r : Ren Γ Δ} {s : U}
    (hr : MatchesRen b r s) (t : Base) :
    MatchesRen b (upRen t r) (b.lift s) := by
  intro t' i
  cases i with
  | here => simp only [upRen, proj, Basis.lift, b.hd_push]
  | there j =>
    simp only [upRen, proj, Basis.lift, b.assoc, b.tl_push]
    rw [← b.assoc, hr j]

theorem matchesRen_wk {U : Type} {domain : Option U} (b : Basis U domain) (t : Base) {Γ : Ctx} :
    MatchesRen b (fun {t'} (i : Var Γ t') => Var.there (t := t) i) b.tl := fun _ => rfl

theorem matchesRen_shift2 {U : Type} {domain : Option U} (b : Basis U domain) {Γ : Ctx} :
    MatchesRen b (upRen num (fun {t'} (i : Var Γ t') => Var.there (t := sets) i))
      (b.push b.hd (b.dot b.tl b.tl)) :=
  MatchesRen.lift (matchesRen_wk b sets (Γ := Γ)) num

theorem transNum_ren {U : Type} {domain : Option U} (b : Basis U domain) {Γ Δ : Ctx} {r : Ren Γ Δ} {s : U}
    (hr : MatchesRen b r s) : (a : Power.Term Γ num) →
    transNum b (ren r a) = b.dot (transNum b a) s
  | .var i => by simp only [ren, transNum, hr i]
  | .zero => by simp only [ren, transNum, b.zeroT_dot]
  | .succ a => by simp only [ren, transNum, transNum_ren b hr a, b.succT_dot]
  | .add a c => by simp only [ren, transNum, transNum_ren b hr a, transNum_ren b hr c, b.addT_dot]
  | .mul a c => by simp only [ren, transNum, transNum_ren b hr a, transNum_ren b hr c, b.mulT_dot]

theorem transPred_ren {U : Type} {domain : Option U} (b : Basis U domain) {Γ Δ : Ctx} {r : Ren Γ Δ} {s : U}
    (hr : MatchesRen b r s) : (p : Pred Γ) →
    transPred b (ren r p) = b.dot (transPred b p) s
  | .eq a c => by simp only [ren, transPred, transNum_ren b hr, b.eq_dot]
  | .mem a (.var i) => by simp only [ren, transPred, transNum_ren b hr, hr i, b.mem_dot]
  | .mem a (.name q) => by
    simp only [ren, transPred, transNum_ren b hr]
    have ihq : transPred b (ren (upRen num r) q) = b.dot (transPred b q) (b.lift s) :=
      transPred_ren b (hr.lift num) q
    rw [ihq, b.assoc, b.lift_plug]
    simp only [Basis.plug, b.assoc, b.push_dot, b.left]
  | .bot => by simp only [ren, transPred, b.fls_dot]
  | .meet p q => by simp only [ren, transPred, transPred_ren b hr p, transPred_ren b hr q, b.conj_dot]
  | .imp p q => by simp only [ren, transPred, transPred_ren b hr p, transPred_ren b hr q, b.imp_dot]
  | .all num p => by simp only [ren, transPred, transPred_ren b (hr.lift num) p, b.allN_dot]
  | .all sets p => by simp only [ren, transPred, transPred_ren b (hr.lift sets) p, b.all_dot]

theorem transPred_wk {U : Type} {domain : Option U} (b : Basis U domain) (t : Base) {Γ : Ctx} (p : Pred Γ) :
    transPred b (wk t p) = b.dot (transPred b p) b.tl :=
  transPred_ren b (matchesRen_wk b t) p

theorem MatchesSub.lift {U : Type} {domain : Option U} {b : Basis U domain} {Γ Δ : Ctx} {σ : Sub Γ Δ} {s : U}
    (hσ : MatchesSub b σ s) (t : Base) :
    MatchesSub b (upSub t σ) (b.lift s) := by
  constructor
  · intro i
    cases i with
    | here => simp only [upSub, proj, transNum, Basis.lift, b.hd_push]
    | there j =>
      simp only [upSub, proj, Basis.lift, b.assoc, b.tl_push]
      rw [← b.assoc, hσ.1 j, ← transNum_ren b (matchesRen_wk b t)]
      rfl
  · intro i
    cases i with
    | here => exact ⟨.here, rfl, by simp only [proj, Basis.lift, b.hd_push]⟩
    | there j =>
      obtain ⟨k, hk, he⟩ := hσ.2 j
      refine ⟨.there k, by simp only [upSub, hk, wk, ren], ?_⟩
      simp only [proj, Basis.lift, b.assoc, b.tl_push]
      rw [← b.assoc, he]

theorem matchesSub_plugNum {U : Type} {domain : Option U} (b : Basis U domain) {Γ : Ctx} (a : Power.Term Γ num) :
    MatchesSub b (Power.plug a) (b.plug (transNum b a)) := by
  constructor
  · intro i
    cases i with
    | here => simp only [Power.plug, proj, Basis.plug, b.hd_push]
    | there j =>
      simp only [Power.plug, proj, transNum, Basis.plug, b.assoc, b.tl_push, b.right]
  · intro i
    cases i with
    | there j =>
      refine ⟨j, rfl, ?_⟩
      simp only [proj, Basis.plug, b.assoc, b.tl_push, b.right]

theorem matchesSub_plugSet {U : Type} {domain : Option U} (b : Basis U domain) {Γ : Ctx} (k : Var Γ sets) :
    MatchesSub b (Power.plug (.var k)) (b.plug (proj b k)) := by
  constructor
  · intro i
    cases i with
    | there j =>
      simp only [Power.plug, proj, transNum, Basis.plug, b.assoc, b.tl_push, b.right]
  · intro i
    cases i with
    | here => exact ⟨k, rfl, by simp only [proj, Basis.plug, b.hd_push]⟩
    | there j =>
      refine ⟨j, rfl, ?_⟩
      simp only [proj, Basis.plug, b.assoc, b.tl_push, b.right]

theorem transNum_sub {U : Type} {domain : Option U} (b : Basis U domain) {Γ Δ : Ctx} {σ : Sub Γ Δ} {s : U}
    (hσ : MatchesSub b σ s) : (a : Power.Term Γ num) →
    transNum b (sub σ a) = b.dot (transNum b a) s
  | .var i => by simp only [sub, transNum, hσ.1 i]
  | .zero => by simp only [sub, transNum, b.zeroT_dot]
  | .succ a => by simp only [sub, transNum, transNum_sub b hσ a, b.succT_dot]
  | .add a c => by simp only [sub, transNum, transNum_sub b hσ a, transNum_sub b hσ c, b.addT_dot]
  | .mul a c => by simp only [sub, transNum, transNum_sub b hσ a, transNum_sub b hσ c, b.mulT_dot]

theorem transPred_sub {U : Type} {domain : Option U} (b : Basis U domain) {Γ Δ : Ctx} {σ : Sub Γ Δ} {s : U}
    (hσ : MatchesSub b σ s) : (p : Pred Γ) →
    transPred b (sub σ p) = b.dot (transPred b p) s
  | .eq a c => by simp only [sub, transPred, transNum_sub b hσ, b.eq_dot]
  | .mem a (.var i) => by
    obtain ⟨j, hj, he⟩ := hσ.2 i
    simp only [sub, hj, transPred, transNum_sub b hσ, he, b.mem_dot]
  | .mem a (.name q) => by
    simp only [sub, transPred, transNum_sub b hσ]
    have ihq : transPred b (sub (upSub num σ) q) = b.dot (transPred b q) (b.lift s) :=
      transPred_sub b (hσ.lift num) q
    rw [ihq, b.assoc, b.lift_plug]
    simp only [Basis.plug, b.assoc, b.push_dot, b.left]
  | .bot => by simp only [sub, transPred, b.fls_dot]
  | .meet p q => by simp only [sub, transPred, transPred_sub b hσ p, transPred_sub b hσ q, b.conj_dot]
  | .imp p q => by simp only [sub, transPred, transPred_sub b hσ p, transPred_sub b hσ q, b.imp_dot]
  | .all num p => by simp only [sub, transPred, transPred_sub b (hσ.lift num) p, b.allN_dot]
  | .all sets p => by simp only [sub, transPred, transPred_sub b (hσ.lift sets) p, b.all_dot]

theorem transPred_atNum {U : Type} {domain : Option U} (b : Basis U domain) {Γ : Ctx} (p : Pred (num :: Γ))
    (a : Power.Term Γ num) :
    transPred b (atTerm p a) = b.dot (transPred b p) (b.plug (transNum b a)) :=
  transPred_sub b (matchesSub_plugNum b a) p

theorem transPred_atSet {U : Type} {domain : Option U} (b : Basis U domain) {Γ : Ctx} (p : Pred (sets :: Γ))
    (k : Var Γ sets) :
    transPred b (atTerm p (.var k)) = b.dot (transPred b p) (b.plug (proj b k)) :=
  transPred_sub b (matchesSub_plugSet b k) p

/-! ## Proof compilation from `Hstar.Power.Deriv .full` into `Shallow.Basis.Closed` -/

private theorem dot_lift_plug_v1 {U : Type} {domain : Option U} (b : Basis U domain) (a c : U) :
    b.dot (b.dot b.v1 (b.lift (b.plug a))) (b.plug c) = a := by
  simp only [Basis.v1, Basis.lift, Basis.plug, b.assoc, b.tl_push, b.hd_push, b.right]

private theorem dot_lift_plug_v0 {U : Type} {domain : Option U} (b : Basis U domain) (a c : U) :
    b.dot (b.dot b.v0 (b.lift (b.plug a))) (b.plug c) = c := by
  simp only [Basis.v0, Basis.lift, Basis.plug, b.hd_push]

section Compile
variable {U : Type} {domain : Option U} {b : Basis U domain} {V : U → Prop} (h : b.Closed V)
include h

theorem form_transPred : {Γ : Ctx} → (p : Pred Γ) → b.Form V (transPred b p)
  | _, .eq _ _ => by simp only [transPred]; exact h.form_eq _ _
  | _, .mem _ (.var _) => by simp only [transPred]; exact h.form_mem _ _
  | _, .mem _ (.name q) => by simp only [transPred]; exact h.form_sub (form_transPred q) _
  | _, .bot => by simp only [transPred]; exact h.form_fls
  | _, .meet p q => by simp only [transPred]; exact h.form_conj (form_transPred p) (form_transPred q)
  | _, .imp p q => by simp only [transPred]; exact h.form_imp _ _ (form_transPred p) (form_transPred q)
  | _, .all num p => by simp only [transPred]; exact h.form_allN (form_transPred p)
  | _, .all sets p => by simp only [transPred]; exact h.form_all _ (form_transPred p)

theorem form_ctxGuard : (Γ : Ctx) → b.Form V (ctxGuard b Γ)
  | [] => by simp only [ctxGuard]; exact h.form_atom _ _
  | num :: Γ => by
    simp only [ctxGuard]
    exact h.form_conj (h.form_isNum _) (h.form_sub (form_ctxGuard Γ) b.tl)
  | sets :: Γ => by
    simp only [ctxGuard]
    exact h.form_sub (form_ctxGuard Γ) b.tl

private theorem lift_valid {g p : U} (hg : b.Form V g) (hp : b.Form V p) (d : V p) :
    V (b.imp g p) :=
  h.mp _ _ d (h.k_ax p g hp hg)

private theorem ctx_mp {g p q : U} (hg : b.Form V g) (hp : b.Form V p) (hq : b.Form V q)
    (df : V (b.imp g (b.imp p q))) (da : V (b.imp g p)) : V (b.imp g q) :=
  h.mp _ _ da (h.mp _ _ df (h.s_rule hg hp hq))

private theorem ctx_export {g a p : U} (hg : b.Form V g) (ha : b.Form V a) (hp : b.Form V p)
    (d : V (b.imp (b.conj a g) p)) : V (b.imp g (b.imp a p)) := by
  have hc : V (b.imp a (b.imp g (b.conj a g))) := h.conj_intro ha hg
  have hf : V (b.imp g (b.imp a (b.conj a g))) := h.mp _ _ hc (h.imp_flip ha hg (h.form_conj ha hg))
  have h1 : V (b.imp (b.imp a (b.conj a g)) (b.imp a p)) :=
    h.mp _ _ d (h.imp_comp ha (h.form_conj ha hg) hp)
  exact h.imp_trans hg (h.form_imp _ _ ha (h.form_conj ha hg)) (h.form_imp _ _ ha hp) hf h1

private theorem allN_inst {g φ a : U} (hg : b.Form V g) (hφ : b.Form V φ)
    (hd : V (b.imp g (b.allN φ))) (hn : V (b.imp g (b.isNum a))) :
    V (b.imp g (b.dot φ (b.plug a))) := by
  have hi : V (b.imp (b.allN φ) (b.imp (b.isNum a) (b.dot φ (b.plug a)))) := by
    have e := h.inst (b.imp (b.isNum b.hd) φ) a (h.form_imp _ _ (h.form_isNum _) hφ)
    rwa [b.imp_dot, b.isNum_dot, Basis.plug, b.hd_push] at e
  have h1 : V (b.imp g (b.imp (b.isNum a) (b.dot φ (b.plug a)))) :=
    h.imp_trans hg (h.form_allN hφ) (h.form_imp _ _ (h.form_isNum a) (h.form_sub hφ _)) hd hi
  exact ctx_mp h hg (h.form_isNum a) (h.form_sub hφ _) h1 hn

private theorem allN_inst_closed {g φ a : U} (hg : b.Form V g) (hφ : b.Form V φ)
    (hd : V (b.allN φ)) (hn : V (b.imp g (b.isNum a))) :
    V (b.imp g (b.dot φ (b.plug a))) :=
  allN_inst h hg hφ (lift_valid h hg (h.form_allN hφ) hd) hn

private theorem allN2_inst_closed {g φ a c : U} (hg : b.Form V g) (hφ : b.Form V φ)
    (hd : V (b.allN (b.allN φ))) (ha : V (b.imp g (b.isNum a))) (hc : V (b.imp g (b.isNum c))) :
    V (b.imp g (b.dot (b.dot φ (b.lift (b.plug a))) (b.plug c))) := by
  have h1 : V (b.imp g (b.allN (b.dot φ (b.lift (b.plug a))))) := by
    have e := allN_inst_closed h hg (h.form_allN hφ) hd ha
    rwa [b.allN_dot] at e
  exact allN_inst h hg (h.form_sub hφ _) h1 hc

theorem ctx_var_isNum : {Γ : Ctx} → (i : Var Γ num) →
    V (b.imp (ctxGuard b Γ) (b.isNum (proj b i)))
  | num :: Γ, .here => by
    simp only [ctxGuard, proj]
    exact h.conj_left (h.form_isNum b.hd) (h.form_sub (form_ctxGuard h Γ) b.tl)
  | num :: Γ, .there i => by
    simp only [ctxGuard, proj]
    have ih := h.sub _ b.tl (ctx_var_isNum i)
    rw [b.imp_dot, b.isNum_dot] at ih
    exact h.imp_trans (h.form_conj (h.form_isNum b.hd) (h.form_sub (form_ctxGuard h Γ) b.tl))
      (h.form_sub (form_ctxGuard h Γ) b.tl) (h.form_isNum _)
      (h.conj_right (h.form_isNum b.hd) (h.form_sub (form_ctxGuard h Γ) b.tl)) ih
  | sets :: Γ, .there i => by
    simp only [ctxGuard, proj]
    have ih := h.sub _ b.tl (ctx_var_isNum i)
    rwa [b.imp_dot, b.isNum_dot] at ih

theorem ctx_num_isNum {Γ : Ctx} : (a : Power.Term Γ num) →
    V (b.imp (ctxGuard b Γ) (b.isNum (transNum b a)))
  | .var i => by simp only [transNum]; exact ctx_var_isNum h i
  | .zero => by simp only [transNum]; exact lift_valid h (form_ctxGuard h Γ) (h.form_isNum _) h.num_zero
  | .succ a => by
    simp only [transNum]
    have e := allN_inst_closed h (form_ctxGuard h Γ) (h.form_isNum _) h.num_succ (ctx_num_isNum a)
    rwa [b.isNum_dot, b.succT_dot, Basis.v0, Basis.plug, b.hd_push] at e
  | .add a c => by
    simp only [transNum]
    have e := allN2_inst_closed h (form_ctxGuard h Γ) (h.form_isNum _) h.num_add
      (ctx_num_isNum a) (ctx_num_isNum c)
    rwa [b.isNum_dot, b.isNum_dot, b.addT_dot, b.addT_dot,
      dot_lift_plug_v1, dot_lift_plug_v0] at e
  | .mul a c => by
    simp only [transNum]
    have e := allN2_inst_closed h (form_ctxGuard h Γ) (h.form_isNum _) h.num_mul
      (ctx_num_isNum a) (ctx_num_isNum c)
    rwa [b.isNum_dot, b.isNum_dot, b.mulT_dot, b.mulT_dot,
      dot_lift_plug_v1, dot_lift_plug_v0] at e

private theorem ctx_gen_all {g p : U} (hg : b.Form V g) (hp : b.Form V p)
    (d : V (b.imp (b.dot g b.tl) p)) : V (b.imp g (b.all p)) := by
  have h1 : V (b.all (b.imp (b.dot g b.tl) p)) := h.gen _ d
  have h2 : V (b.imp (b.all (b.dot g b.tl)) (b.all p)) :=
    h.mp _ _ h1 (h.dist_all _ _ (h.form_sub hg b.tl) hp)
  exact h.imp_trans hg (h.form_all _ (h.form_sub hg b.tl)) (h.form_all _ hp) (h.vac g hg) h2

private theorem ctx_dist_allN {g p q : U} (hg : b.Form V g) (hp : b.Form V p) (hq : b.Form V q) :
    V (b.imp g (b.imp (b.allN (b.imp p q)) (b.imp (b.allN p) (b.allN q)))) := by
  have hn := h.form_isNum b.hd
  have hs := h.s_rule hn hp hq
  have h2 := h.gen _ hs
  have h3 := h.mp _ _ h2 (h.dist_all _ _ (h.form_imp _ _ hn (h.form_imp _ _ hp hq))
    (h.form_imp _ _ (h.form_imp _ _ hn hp) (h.form_imp _ _ hn hq)))
  have h4 := h.imp_trans (h.form_allN (h.form_imp _ _ hp hq))
    (h.form_all _ (h.form_imp _ _ (h.form_imp _ _ hn hp) (h.form_imp _ _ hn hq)))
    (h.form_imp _ _ (h.form_allN hp) (h.form_allN hq))
    h3 (h.dist_all _ _ (h.form_imp _ _ hn hp) (h.form_imp _ _ hn hq))
  exact lift_valid h hg
    (h.form_imp _ _ (h.form_allN (h.form_imp _ _ hp hq))
      (h.form_imp _ _ (h.form_allN hp) (h.form_allN hq))) h4

private theorem eq_refl_valid (a : U) : V (b.eq a a) := by
  have ha : V (b.atom a a) := h.order_in a a (b.le_refl a)
  exact h.mp _ _ ha (h.mp _ _ ha (h.conj_intro (h.form_atom a a) (h.form_atom a a)))

private theorem eq_symm_valid (a c : U) : V (b.imp (b.eq a c) (b.eq c a)) := by
  have h1 := h.conj_right (h.form_atom a c) (h.form_atom c a)
  have h2 := h.conj_left (h.form_atom a c) (h.form_atom c a)
  have hc := h.conj_intro (h.form_atom c a) (h.form_atom a c)
  have h3 := h.imp_trans (h.form_eq a c) (h.form_atom c a)
    (h.form_imp _ _ (h.form_atom a c) (h.form_eq c a)) h1 hc
  exact ctx_mp h (h.form_eq a c) (h.form_atom a c) (h.form_eq c a) h3 h2

theorem compileDeriv {Γ : Ctx} {p : Pred Γ} (d : Deriv .full p) :
    V (b.imp (ctxGuard b Γ) (transPred b p)) := by
  induction d with
  | @k Γ p q =>
    simp only [transPred]
    exact lift_valid h (form_ctxGuard h Γ) (h.form_imp _ _ (form_transPred h p)
      (h.form_imp _ _ (form_transPred h q) (form_transPred h p)))
      (h.k_ax _ _ (form_transPred h p) (form_transPred h q))
  | @dist Γ p q r =>
    simp only [transPred]
    exact lift_valid h (form_ctxGuard h Γ)
      (h.form_imp _ _ (h.form_imp _ _ (form_transPred h p)
        (h.form_imp _ _ (form_transPred h q) (form_transPred h r)))
        (h.form_imp _ _ (h.form_imp _ _ (form_transPred h p) (form_transPred h q))
          (h.form_imp _ _ (form_transPred h p) (form_transPred h r))))
      (h.s_rule (form_transPred h p) (form_transPred h q) (form_transPred h r))
  | @dne Γ p =>
    simp only [Power.neg, transPred]
    exact lift_valid h (form_ctxGuard h Γ)
      (h.form_imp _ _ (h.form_neg (h.form_neg (form_transPred h p)))
        (form_transPred h p)) (h.dne _ (form_transPred h p))
  | @pair Γ p q =>
    simp only [transPred]
    exact lift_valid h (form_ctxGuard h Γ) (h.form_imp _ _ (form_transPred h p)
      (h.form_imp _ _ (form_transPred h q) (h.form_conj (form_transPred h p) (form_transPred h q))))
      (h.conj_intro (form_transPred h p) (form_transPred h q))
  | @left Γ p q =>
    simp only [transPred]
    exact lift_valid h (form_ctxGuard h Γ)
      (h.form_imp _ _ (h.form_conj (form_transPred h p) (form_transPred h q))
        (form_transPred h p)) (h.conj_left (form_transPred h p) (form_transPred h q))
  | @right Γ p q =>
    simp only [transPred]
    exact lift_valid h (form_ctxGuard h Γ)
      (h.form_imp _ _ (h.form_conj (form_transPred h p) (form_transPred h q))
        (form_transPred h q)) (h.conj_right (form_transPred h p) (form_transPred h q))
  | @mp Γ p q _ _ ihf iha =>
    simp only [transPred] at ihf
    exact ctx_mp h (form_ctxGuard h Γ) (form_transPred h p) (form_transPred h q) ihf iha
  | @instN Γ q a =>
    have hgΓ := form_ctxGuard h Γ
    have hq := form_transPred h q
    have ha := ctx_num_isNum h a
    have hi : V (b.imp (b.allN (transPred b q))
        (b.imp (b.isNum (transNum b a)) (b.dot (transPred b q) (b.plug (transNum b a))))) := by
      have e := h.inst (b.imp (b.isNum b.hd) (transPred b q)) (transNum b a)
        (h.form_imp _ _ (h.form_isNum _) hq)
      rwa [b.imp_dot, b.isNum_dot, Basis.plug, b.hd_push] at e
    have h1 := h.mp _ _ hi (h.imp_flip (h.form_allN hq) (h.form_isNum _) (h.form_sub hq _))
    have h2 := h.imp_trans hgΓ (h.form_isNum _)
      (h.form_imp _ _ (h.form_allN hq) (h.form_sub hq _)) ha h1
    simpa only [transPred, transPred_atNum] using h2
  | @instS Γ q i =>
    have hgΓ := form_ctxGuard h Γ
    have hq := form_transPred h q
    have hi := h.inst (transPred b q) (proj b i) hq
    have h1 := lift_valid h hgΓ (h.form_imp _ _ (h.form_all _ hq) (h.form_sub hq _)) hi
    simpa only [transPred, transPred_atSet] using h1
  | @distAll Γ s p q =>
    have hgΓ := form_ctxGuard h Γ
    cases s with
    | num =>
      simp only [transPred]
      exact ctx_dist_allN h hgΓ (form_transPred h p) (form_transPred h q)
    | sets =>
      simp only [transPred]
      exact lift_valid h hgΓ
        (h.form_imp _ _ (h.form_all _ (h.form_imp _ _ (form_transPred h p) (form_transPred h q)))
          (h.form_imp _ _ (h.form_all _ (form_transPred h p)) (h.form_all _ (form_transPred h q))))
        (h.dist_all _ _ (form_transPred h p) (form_transPred h q))
  | @vac Γ s p =>
    have hgΓ := form_ctxGuard h Γ
    have hp := form_transPred h p
    cases s with
    | num =>
      have hk := h.k_ax (b.dot (transPred b p) b.tl) (b.isNum b.hd)
        (h.form_sub hp b.tl) (h.form_isNum b.hd)
      have h1 := h.mp _ _ (h.gen _ hk)
        (h.dist_all _ _ (h.form_sub hp b.tl) (h.form_imp _ _ (h.form_isNum b.hd) (h.form_sub hp b.tl)))
      have h2 := h.imp_trans hp (h.form_all _ (h.form_sub hp b.tl)) (h.form_allN (h.form_sub hp b.tl))
        (h.vac _ hp) h1
      have h3 := lift_valid h hgΓ (h.form_imp _ _ hp (h.form_allN (h.form_sub hp b.tl))) h2
      simpa only [transPred, transPred_wk] using h3
    | sets =>
      have h1 := lift_valid h hgΓ (h.form_imp _ _ hp (h.form_all _ (h.form_sub hp b.tl))) (h.vac _ hp)
      simpa only [transPred, transPred_wk] using h1
  | @generalize Γ s p _ ih =>
    have hgΓ := form_ctxGuard h Γ
    have hp := form_transPred h p
    cases s with
    | num =>
      simp only [ctxGuard] at ih
      simp only [transPred]
      have hexp := ctx_export h (h.form_sub hgΓ b.tl) (h.form_isNum b.hd) hp ih
      exact ctx_gen_all h hgΓ (h.form_imp _ _ (h.form_isNum b.hd) hp) hexp
    | sets =>
      simp only [ctxGuard] at ih
      simp only [transPred]
      exact ctx_gen_all h hgΓ hp ih
  | @eqRefl Γ a =>
    simp only [transPred]
    exact lift_valid h (form_ctxGuard h Γ) (h.form_eq _ _) (eq_refl_valid h _)
  | @replace Γ a c q =>
    have hgΓ := form_ctxGuard h Γ
    have hq := form_transPred h q
    have hleib := h.leibniz_rule (φ := transPred b q) (a := transNum b c) (x := transNum b a) hq
    have hsym := eq_symm_valid h (transNum b a) (transNum b c)
    have h1 := h.imp_trans (h.form_eq _ _) (h.form_eq _ _)
      (h.form_imp _ _ (h.form_sub hq _) (h.form_sub hq _)) hsym hleib
    have h2 := lift_valid h hgΓ
      (h.form_imp _ _ (h.form_eq _ _) (h.form_imp _ _ (h.form_sub hq _) (h.form_sub hq _))) h1
    simpa only [transPred, transPred_atNum] using h2
  | @disjoint Γ a =>
    have e := allN_inst_closed h (form_ctxGuard h Γ)
      (h.form_neg (h.form_eq _ _)) h.disjoint (ctx_num_isNum h a)
    simpa only [Power.neg, Basis.neg, transPred, transNum, b.imp_dot, b.fls_dot, b.eq_dot,
      b.succT_dot, b.zeroT_dot, Basis.v0, Basis.plug, b.hd_push] using e
  | @injective Γ a c =>
    have e := allN2_inst_closed h (form_ctxGuard h Γ)
      (h.form_imp _ _ (h.form_eq _ _) (h.form_eq _ _)) h.injective
      (ctx_num_isNum h a) (ctx_num_isNum h c)
    simpa only [transPred, transNum, b.imp_dot, b.eq_dot, b.succT_dot,
      dot_lift_plug_v1, dot_lift_plug_v0] using e
  | @addZ Γ a =>
    have e := allN_inst_closed h (form_ctxGuard h Γ)
      (h.form_eq _ _) h.add_zero (ctx_num_isNum h a)
    simpa only [transPred, transNum, b.eq_dot, b.addT_dot, b.zeroT_dot,
      Basis.v0, Basis.plug, b.hd_push] using e
  | @addS Γ a c =>
    have e := allN2_inst_closed h (form_ctxGuard h Γ)
      (h.form_eq _ _) h.add_succ (ctx_num_isNum h a) (ctx_num_isNum h c)
    simpa only [transPred, transNum, b.eq_dot, b.addT_dot, b.succT_dot,
      dot_lift_plug_v1, dot_lift_plug_v0] using e
  | @mulZ Γ a =>
    have e := allN_inst_closed h (form_ctxGuard h Γ)
      (h.form_eq _ _) h.mul_zero (ctx_num_isNum h a)
    simpa only [transPred, transNum, b.eq_dot, b.mulT_dot, b.zeroT_dot,
      Basis.v0, Basis.plug, b.hd_push] using e
  | @mulS Γ a c =>
    have e := allN2_inst_closed h (form_ctxGuard h Γ)
      (h.form_eq _ _) h.mul_succ (ctx_num_isNum h a) (ctx_num_isNum h c)
    simpa only [transPred, transNum, b.eq_dot, b.mulT_dot, b.addT_dot, b.succT_dot,
      dot_lift_plug_v1, dot_lift_plug_v0] using e
  | @extra Γ p ax =>
    cases ax with
    | induct i =>
      have hgΓ := form_ctxGuard h Γ
      have hbody : b.Form V (b.imp (b.mem b.zeroT b.v0)
          (b.imp (b.allN (b.imp (b.mem b.v0 b.v1) (b.mem (b.succT b.v0) b.v1)))
            (b.allN (b.mem b.v0 b.v1)))) :=
        h.form_imp _ _ (h.form_mem _ _)
          (h.form_imp _ _ (h.form_allN (h.form_imp _ _ (h.form_mem _ _) (h.form_mem _ _)))
            (h.form_allN (h.form_mem _ _)))
      have hi := h.mp _ _ h.set_induct (h.inst _ (proj b i) hbody)
      have hrew : b.dot (b.imp (b.mem b.zeroT b.v0)
          (b.imp (b.allN (b.imp (b.mem b.v0 b.v1) (b.mem (b.succT b.v0) b.v1)))
            (b.allN (b.mem b.v0 b.v1)))) (b.plug (proj b i)) =
          transPred b (inductionLaw (.var i)) := by
        simp only [inductionLaw, extn, head, wk, ren, transPred, transNum, proj,
          b.imp_dot, b.mem_dot, b.zeroT_dot, b.allN_dot, b.succT_dot,
          Basis.v0, Basis.v1, Basis.plug, Basis.lift, b.hd_push, b.assoc, b.tl_push]
        rw [← b.assoc, b.hd_push]
      rw [hrew] at hi
      exact lift_valid h hgΓ (form_transPred h _) hi
    | collect q _ =>
      have hgΓ := form_ctxGuard h Γ
      have hc := h.comprehension (transPred b q) (form_transPred h q)
      have hrew : b.compAxiom (transPred b q) = transPred b (comprehension q) := by
        simp only [Basis.compAxiom, comprehension, someOf, describes, iffOf, Power.neg, extn, head,
          wk, ren, transPred, transNum, proj, Basis.existsS, Basis.iff, Basis.neg, Basis.v0, Basis.v1]
        rw [transPred_ren b (matchesRen_shift2 b) q]
      rw [hrew] at hc
      exact lift_valid h hgΓ (form_transPred h _) hc

end Compile

/-! ## Concrete semantic faithfulness and soundness in `Completion` -/

open PartrecCompiler (addC mulC add_num mul_num)

/-- An actual `Completion` stack `e` agrees with a semantic environment `ρ`. -/
def EnvMatch : {Γ : Ctx} → Completion → Env Γ → Prop
  | [], _, _ => True
  | Base.num :: _, e, ρ =>
      app concrete.hd e = embed (PartrecCompiler.num (ρ .here)) ∧
      EnvMatch (app concrete.tl e) (fun i => ρ (.there i))
  | Base.sets :: _, e, ρ =>
      (∀ n : ℕ, app (app concrete.hd e) (embed (PartrecCompiler.num n)) = embed (⊥ : Behavior) ↔ ρ .here n) ∧
      EnvMatch (app concrete.tl e) (fun i => ρ (.there i))

theorem EnvMatch.varNum : {Γ : Ctx} → {e : Completion} → {ρ : Env Γ} → EnvMatch e ρ →
    (i : Var Γ Base.num) → app (proj concrete i) e = embed (PartrecCompiler.num (ρ i))
  | Base.num :: _, _, _, he, .here => he.1
  | Base.num :: _, e, _, he, .there j => by
    change app (comp (proj concrete j) concrete.tl) e = _
    rw [comp_apply]
    exact EnvMatch.varNum he.2 j
  | Base.sets :: _, e, _, he, .there j => by
    change app (comp (proj concrete j) concrete.tl) e = _
    rw [comp_apply]
    exact EnvMatch.varNum he.2 j

theorem EnvMatch.varSet : {Γ : Ctx} → {e : Completion} → {ρ : Env Γ} → EnvMatch e ρ →
    (i : Var Γ Base.sets) → (n : ℕ) →
    app (app (proj concrete i) e) (embed (PartrecCompiler.num n)) = embed (⊥ : Behavior) ↔ ρ i n
  | Base.sets :: _, _, _, he, .here, n => he.1 n
  | Base.num :: _, e, _, he, .there j, n => by
    change app (app (comp (proj concrete j) concrete.tl) e) _ = _ ↔ _
    rw [comp_apply]
    exact EnvMatch.varSet he.2 j n
  | Base.sets :: _, e, _, he, .there j, n => by
    change app (app (comp (proj concrete j) concrete.tl) e) _ = _ ↔ _
    rw [comp_apply]
    exact EnvMatch.varSet he.2 j n

theorem EnvMatch.numEval {Γ : Ctx} {e : Completion} {ρ : Env Γ} (he : EnvMatch e ρ) :
    (a : Power.Term Γ Base.num) →
    app (transNum concrete a) e = embed (PartrecCompiler.num (Power.eval ρ a))
  | .var i => by simp only [transNum, Power.eval]; exact he.varNum i
  | .zero => by simp only [transNum, Power.eval]; exact Basis.zeroT_at e
  | .succ a => by
    simp only [transNum, Power.eval]
    rw [Basis.succT_at, he.numEval a, app_embed]
    rfl
  | .add a c => by
    simp only [transNum, Power.eval]
    rw [Basis.addT_at, he.numEval a, he.numEval c, app_embed, app_embed, add_num]
    rfl
  | .mul a c => by
    simp only [transNum, Power.eval]
    rw [Basis.mulT_at, he.numEval a, he.numEval c, app_embed, app_embed, mul_num]
    rfl

theorem EnvMatch.consNum {Γ : Ctx} {e : Completion} {ρ : Env Γ} (he : EnvMatch e ρ) (n : ℕ) :
    EnvMatch (pair (embed (PartrecCompiler.num n)) e) (Power.push (s := Base.num) ρ n) := by
  refine ⟨hd_pair _ _, ?_⟩
  rw [tl_pair]
  exact he

theorem EnvMatch.consSet {Γ : Ctx} {e : Completion} {ρ : Env Γ} (he : EnvMatch e ρ)
    (x : Completion) :
    EnvMatch (pair x e)
      (Power.push (s := Base.sets) ρ
        (fun n => app x (embed (PartrecCompiler.num n)) = embed (⊥ : Behavior))) := by
  refine ⟨fun n => by rw [hd_pair]; rfl, ?_⟩
  rw [tl_pair]
  exact he

theorem EnvMatch.predDecodes {Γ : Ctx} : (p : Pred Γ) → {e : Completion} → {ρ : Env Γ} →
    EnvMatch e ρ → Decodes (app (transPred concrete p) e) (Power.eval ρ p)
  | .eq a c, e, ρ, he => by
    simp only [transPred, Power.eval]
    have hd := decodes_eq (transNum concrete a) (transNum concrete c) e
    rw [he.numEval a, he.numEval c] at hd
    have heq : (embed (PartrecCompiler.num (Power.eval ρ a)) =
        embed (PartrecCompiler.num (Power.eval ρ c))) = (Power.eval ρ a = Power.eval ρ c) :=
      propext ⟨Cut.num_inj, fun h => h ▸ rfl⟩
    exact heq ▸ hd
  | .mem a (.var i), e, ρ, he => by
    simp only [transPred, Power.eval]
    have hm := decodes_mem (transNum concrete a) (proj concrete i) e
    rw [he.numEval a] at hm
    exact (propext (he.varSet i (Power.eval ρ a))) ▸ hm
  | .mem a (.name q), e, ρ, he => by
    simp only [transPred, Power.eval]
    change Decodes (app (comp (transPred concrete q) (concrete.plug (transNum concrete a))) e) _
    rw [comp_apply, Basis.plug, push_at, he.numEval a]
    change Decodes (app (transPred concrete q) (pair (embed (PartrecCompiler.num (Power.eval ρ a)))
      (app (embed (Algebra.denote Hstar.Term.identity)) e))) _
    rw [identity_apply]
    exact EnvMatch.predDecodes q (he.consNum (Power.eval ρ a))
  | .bot, e, _, _ => by simp only [transPred, Power.eval]; exact decodes_fls e
  | .meet p q, e, ρ, he => by
    simp only [transPred, Power.eval]
    exact decodes_conj (EnvMatch.predDecodes p he) (EnvMatch.predDecodes q he)
  | .imp p q, e, ρ, he => by
    simp only [transPred, Power.eval]
    rw [imp_at]
    exact .imp (EnvMatch.predDecodes p he) (EnvMatch.predDecodes q he)
  | .all Base.num p, e, ρ, he => by
    simp only [transPred, Power.eval]
    have hP : ∀ x : Completion, ∃ P : Prop, Decodes (app (transPred concrete p) (pair x e)) P :=
      (form_iff _).mp (form_transPred checked p) |> fun hf x => hf (pair x e)
    choose P hPx using hP
    have hagree (n : ℕ) : P (embed (PartrecCompiler.num n)) =
        Power.eval (Power.push (s := Base.num) ρ n) p :=
      Decodes.unique (hPx (embed (PartrecCompiler.num n))) (EnvMatch.predDecodes p (he.consNum n))
    have hd := decodes_allN (P := P) hPx
    have heq : (∀ n : ℕ, P (embed (PartrecCompiler.num n))) =
        (∀ n : ℕ, Power.eval (Power.push (s := Base.num) ρ n) p) := by
      simp only [hagree]
    exact heq ▸ hd
  | .all Base.sets p, e, ρ, he => by
    simp only [transPred, Power.eval]
    have heq : (∀ x : Completion,
          Power.eval (Power.push (s := Base.sets) ρ
            (fun n => app x (embed (PartrecCompiler.num n)) = embed (⊥ : Behavior))) p) =
        (∀ s : ℕ → Prop, Power.eval (Power.push (s := Base.sets) ρ s) p) := by
      apply propext
      constructor
      · intro hx s
        have hrepr : (fun n : ℕ => app (Kernel.reprSet {k | s k})
            (embed (PartrecCompiler.num n)) = embed (⊥ : Behavior)) = s := by
          funext n
          exact propext (by
            change n ∈ Kernel.extent (Kernel.reprSet {k | s k}) ↔ s n
            rw [Kernel.extent_repr]; rfl)
        simpa only [hrepr] using hx (Kernel.reprSet {k | s k})
      · intro hs x
        exact hs _
    rw [all_at, ← heq]
    refine .all fun x => ?_
    rw [Cut.OpenModel.body_at]
    exact EnvMatch.predDecodes p (he.consSet x)

def singletonEnv (n : ℕ) : Env [Base.num]
  | _, .here => n

theorem prog_eval (a : Power.Term [Base.num] Base.num) (n : ℕ) :
    app (prog concrete a) (embed (PartrecCompiler.num n)) =
      embed (PartrecCompiler.num (Power.eval (singletonEnv n) a)) := by
  have he := prog_dot_hd concrete a
  have h1 := congrArg (fun f => app f (pair (embed (PartrecCompiler.num n)) (embed (⊥ : Behavior)))) he
  change app (comp (prog concrete a) concrete.hd) _ = _ at h1
  rw [comp_apply, hd_pair] at h1
  rw [h1]
  have hm : EnvMatch (pair (embed (PartrecCompiler.num n)) (embed (⊥ : Behavior)))
      (singletonEnv n) := ⟨hd_pair _ _, trivial⟩
  exact hm.numEval a

end Hstar.Observation.Completion.Shallow

/-! ## Public headline theorems -/

namespace Hstar.Power

open Hstar.Observation
open Hstar.Observation.Completion
open Hstar.Observation.Completion.Shallow
open Hstar.Observation.Completion.Shallow.Basis (concrete Valid Decodes checked)

/-- Full second-order arithmetic (`Deriv .full`) translates directly into any
`Shallow.Basis.Closed` predicate with one unary predicate and zero syntax tags. -/
theorem shallow_translation {U : Type} {domain : Option U} {b : Shallow.Basis U domain} {V : U → Prop}
    (h : b.Closed V) {q : Pred []} (d : Deriv .full q) :
    V (Shallow.transPred b q) := by
  have hd := Shallow.compileDeriv h d
  have hg : V (Shallow.ctxGuard b []) := by
    simp only [Shallow.ctxGuard]
    exact h.order_in _ _ (b.le_refl _)
  exact h.mp _ _ hg hd

/-- Soundness of the shallow calculus on closed second-order sentences. -/
theorem shallow_sound (q : Pred [])
    (h : Valid (Shallow.transPred concrete q)) :
    Holds (Γ := []) (fun v => nomatch v) q := by
  obtain ⟨P, hP, hp⟩ := h (embed (⊥ : Behavior))
  have hd := Shallow.EnvMatch.predDecodes (e := embed (⊥ : Behavior))
    (ρ := fun v => nomatch v) q trivial
  exact (Decodes.unique hd hP).mpr hp

/-- Direct shallow export of any `Z_2`-proved universal numerical equation into
a guarded combinator order equivalence (zero `OpenBasis`, zero auxiliary predicates). -/
theorem shallow_export_eq {U : Type} {domain : Option U} {b : Shallow.Basis U domain} {V : U → Prop}
    (h : b.Closed V) {a c : Term [.num] .num}
    (d : Deriv .full (.all .num (.eq a c))) :
    b.le (b.ap b.natGuard (Shallow.prog b a)) (b.ap b.natGuard (Shallow.prog b c)) ∧
    b.le (b.ap b.natGuard (Shallow.prog b c)) (b.ap b.natGuard (Shallow.prog b a)) := by
  have hv : V (b.allN (b.eq (Shallow.transNum b a) (Shallow.transNum b c))) := by
    have h0 := shallow_translation h d
    simpa only [Shallow.transPred] using h0
  have ha := Shallow.prog_dot_hd b a
  have hc := Shallow.prog_dot_hd b c
  have h1 : V (b.allN (b.atom (b.dot (Shallow.prog b a) b.hd) (b.dot (Shallow.prog b c) b.hd))) := by
    rw [ha, hc]
    have hL := h.conj_left (h.form_atom (Shallow.transNum b a) (Shallow.transNum b c))
      (h.form_atom (Shallow.transNum b c) (Shallow.transNum b a))
    have hstep := h.mp _ _ (h.gen _ (h.mp _ _ hL
      (h.imp_comp (h.form_isNum b.hd) (h.form_eq _ _) (h.form_atom _ _))))
      (h.dist_all _ _ (h.form_imp _ _ (h.form_isNum b.hd) (h.form_eq _ _))
        (h.form_imp _ _ (h.form_isNum b.hd) (h.form_atom _ _)))
    exact h.mp _ _ hv hstep
  have h2 : V (b.allN (b.atom (b.dot (Shallow.prog b c) b.hd) (b.dot (Shallow.prog b a) b.hd))) := by
    rw [ha, hc]
    have hR := h.conj_right (h.form_atom (Shallow.transNum b a) (Shallow.transNum b c))
      (h.form_atom (Shallow.transNum b c) (Shallow.transNum b a))
    have hstep := h.mp _ _ (h.gen _ (h.mp _ _ hR
      (h.imp_comp (h.form_isNum b.hd) (h.form_eq _ _) (h.form_atom _ _))))
      (h.dist_all _ _ (h.form_imp _ _ (h.form_isNum b.hd) (h.form_eq _ _))
        (h.form_imp _ _ (h.form_isNum b.hd) (h.form_atom _ _)))
    exact h.mp _ _ hv hstep
  exact ⟨h.nat_out _ _ h1, h.nat_out _ _ h2⟩

/-- In `Completion`, any `Z_2`-proved universal arithmetic identity yields an
exact guarded combinator equality `G (prog a) = G (prog c)`. -/
theorem shallow_export_eq_completion {a c : Term [.num] .num}
    (d : Deriv .full (.all .num (.eq a c))) :
    app (embed natGuard) (Shallow.prog concrete a) =
      app (embed natGuard) (Shallow.prog concrete c) := by
  obtain ⟨h1, h2⟩ := shallow_export_eq checked d
  exact le_antisymm h1 h2

/-- Concrete end-to-end shallow export: `G (λn. addC n 0) = G I`. -/
theorem shallow_export_add_zero :
    app (embed natGuard) (Shallow.prog concrete (.add (.var .here) .zero)) =
      app (embed natGuard) (Shallow.prog concrete (.var .here)) :=
  shallow_export_eq_completion (.generalize (.addZ (.var .here)))

end Hstar.Power
