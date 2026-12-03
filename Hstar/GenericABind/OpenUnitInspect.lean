module

import Hstar.GenericABind.Relabel
import Hstar.GenericABind.RetractionOrder
import Mathlib.Data.List.Forall2
public import Hstar.GenericABind.FrameForwarding
public import Hstar.GenericABind.OpenUnitSteps
import Hstar.GenericABind.OpenUnitCases
import Hstar.GenericABind.Reducer

/-! Inspection and forwarding cases of the open unit law. A rejected or
defective operand is transferred by running its readback, reopened inside
the frame stack, to TOP. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Behavior)
open Observation.Behavior

/-- A bound for the readback values of the first `B` rigid names. -/
def boundBelow {n : Nat} (σ : Nat → Expr n) : Nat → Nat
  | 0 => 0
  | B + 1 => max (boundBelow σ B) (σ B).nameBound

theorem le_boundBelow {n : Nat} (σ : Nat → Expr n) {j B : Nat} (hj : j < B) :
    (σ j).nameBound ≤ boundBelow σ B := by
  induction B with
  | zero => omega
  | succ B ih =>
    simp only [boundBelow]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
    · exact Nat.le_trans (ih hj) (Nat.le_max_left _ _)
    · subst hj
      exact Nat.le_max_right _ _

/-- A frame stack whose innermost inspection reaches TOP under every
instantiation exposes TOP contextually. -/
theorem top_le_insp {m : Nat} (F : Frame m) (b : Nat) (args : List (Expr m)) (W : Expr m) (N : Nat)
    (hW : ∀ (ρ : Fin m → Expr 0) next, N ≤ next → RigidInst ρ next →
      ∃ last, Exposes next ((Expr.atom (.retract b)).app (W.subst ρ)) [] last .top) :
    Less (.code .top) ((Frame.insp F b 0 args).fill W) := by
  obtain ⟨last, run⟩ := Frame.insp_exposes_top F b 0 args N (W := W) hW
    (max N ((Frame.insp F b 0 args).fill W).nameBound) (Nat.le_max_left _ _)
  exact top_le_of_exposes (LiveAt.of_bound (Nat.le_max_right _ _)) run

theorem RigidLike.subst_testSection {n : Nat} {σ : Nat → Expr n} (hσ : RigidLike σ) {ρ : Fin n → Expr 0}
    {B : Nat} (hρ : RigidInst ρ B) {j c : Nat} (h : (σ j).subst ρ = Expr.testSection c) :
    σ j = Expr.testSection c := by
  rcases hσ j with ⟨i, hi⟩ | ⟨m, hm⟩ | ⟨c', hc⟩
  · obtain ⟨m, _, hm⟩ := hρ i
    rw [hi] at h
    change ρ i = _ at h
    rw [hm] at h
    cases h
  · rw [hm] at h
    cases h
  · rw [hc] at h ⊢
    simpa [Expr.testSection, Expr.subst] using h

/-- Instantiating the frame variables and binding fresh names preserves the
conditions on a readback. -/
theorem readOK_bindFresh {n : Nat} {σ : Nat → Expr n} {next mid last : Nat} (hσ : ReadOK σ next last)
    {ρ : Fin n → Expr 0} {B : Nat} (hρ : RigidInst ρ B) (hnm : next ≤ mid) (zs : List Nat)
    (hz : ∀ y ∈ zs, y < mid) (N : Nat) :
    ReadOK (bindFresh (fun j => (σ j).subst ρ) N zs) mid last := by
  have hgen (P : Expr 0 → Prop) (hr : ∀ m, P (.atom (.rigid m))) :
      ∀ (τ : Nat → Expr 0) (N : Nat) (zs : List Nat), (∀ j, P (τ j)) → ∀ j, P (bindFresh τ N zs j) := by
    intro τ N zs hτ'
    induction zs generalizing τ N with
    | nil => exact hτ'
    | cons z zs ih =>
      apply ih
      intro j
      by_cases hj : j = z
      · subst hj
        rw [Function.update_self]
        exact hr _
      · rw [Function.update_of_ne hj]
        exact hτ' j
  refine ⟨?_, ?_, ?_⟩
  · intro j
    refine hgen (fun x => (∃ j, x = .var j) ∨ (∃ m, x = .atom (.rigid m)) ∨ (∃ c, x = Expr.testSection c))
      (fun m => Or.inr (Or.inl ⟨m, rfl⟩)) _ N zs (fun j => ?_) j
    rcases hσ.like j with ⟨i, hi⟩ | ⟨m, hm⟩ | ⟨c, hc⟩
    · obtain ⟨m, _, hm⟩ := hρ i
      rw [hi]
      exact Or.inr (Or.inl ⟨m, hm⟩)
    · rw [hm]
      exact Or.inr (Or.inl ⟨m, rfl⟩)
    · rw [hc]
      exact Or.inr (Or.inr ⟨c, rfl⟩)
  · intro j c hj
    exact hgen (fun x => ∀ c, x = Expr.testSection c → last ≤ c) (fun m c hm => by cases hm) _ N zs
      (fun j c hc => hσ.ts j c (hσ.like.subst_testSection hρ hc)) j c hj
  · intro j hj
    have hjz : j ∉ zs := fun hm => by have := hz j hm; omega
    rw [bindFresh_not_mem _ _ hjz, hσ.dflt j (Nat.le_trans hnm hj)]
    rfl

theorem MarkedStack.getElem? {a : Nat} {xs xs' : List (Expr 0)} (h : MarkedStack a xs xs')
    {i : Nat} {x : Expr 0} (hx : xs[i]? = some x) : ∃ x', xs'[i]? = some x' ∧ Marked a x x' := by
  induction h generalizing i with
  | nil => simp at hx
  | cons hy _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx ⊢
      subst hx
      exact ⟨_, rfl, hy⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hx ⊢
      exact ih hx

/-- The standard bound for fresh names in a reopened readback. -/
def openBound {n : Nat} (σ : Nat → Expr n) (next mid last : Nat) : Nat :=
  max last (max mid (boundBelow σ next))

theorem reject_top_open {n : Nat} {σ : Nat → Expr n} {next last : Nat} (hσ : ReadOK σ next last)
    (h : Head) (b : Nat)
    (hbare : ∀ c, h.atom = some (.retract c) → h.args = [])
    (hsec : h.atom = some (.sec b) → h.args.length ≠ h.binders.length + 1)
    (hts : ∀ i, h.atom = some (.rigid i) → i ∉ h.binders → σ i = Expr.testSection b →
      h.args.length ≠ h.binders.length)
    (ρ : Fin n → Expr 0) {B : Nat} (hρ : RigidInst ρ B) (next1 : Nat) :
    ∃ last0, Exposes next1 ((Expr.atom (.retract b)).app ((h.readback σ).subst ρ)) [] last0 .top := by
  obtain ⟨last0, h', run, hm⟩ := h.readback_exposes_reject σ hσ.like ρ hρ b hbare hsec hts next1
  exact ⟨last0, .app (.mismatch run hm)⟩

theorem forward_top_open {n : Nat} {σ : Nat → Expr n} {next mid last : Nat} (hσ : ReadOK σ next last)
    (hnm : next ≤ mid) (b : Nat) (z : List Nat) (hnd : z.Nodup) (hz : ∀ y ∈ z, y < mid)
    (p : Expr 0) (fs : List (Expr 0)) (hlen : fs.length = z.length)
    {i : Nat} {f : Expr 0} (hf : fs[i]? = some f) {nm : Nat} (hn : z[i]? = some nm)
    (hlive : LiveAt mid f)
    (hgoal : ForwardGoal mid last nm (f.round (z.filter (· != nm))))
    (ρ : Fin n → Expr 0) (next1 : Nat) (hN : openBound σ next mid last ≤ next1) (hρ : RigidInst ρ next1) :
    ∃ last0, Exposes next1 ((Expr.atom (.retract b)).app
      ((readLambdas σ ((p :: fs).foldl Expr.app (.atom (.sec b))) z).subst ρ)) [] last0 .top := by
  rw [readLambdas_subst]
  let τ : Nat → Expr 0 := fun j => (σ j).subst ρ
  have hbN : boundBelow σ next ≤ next1 := by simp only [openBound] at hN; omega
  have hlN : last ≤ next1 := by simp only [openBound] at hN; omega
  have hmN : mid ≤ next1 := by simp only [openBound] at hN; omega
  have hτlive : ∀ j, j < mid → j ∉ z → LiveAt next1 (τ j) := by
    intro j hj _
    apply LiveAt.subst _ ρ (fun k => by obtain ⟨m, hm, he⟩ := hρ k; rw [he]; exact .atom _ hm)
    by_cases hjn : j < next
    · exact LiveAt.of_bound ((le_boundBelow σ hjn).trans hbN)
    · rw [hσ.dflt j (by omega)]
      exact .atom _ (by simp only [Atom.index]; omega)
  have hi : i < z.length := (List.getElem?_eq_some_iff.mp hn).1
  have hok := readOK_bindFresh hσ hρ hnm z hz next1
  have hfresh : ∀ j, bindFresh τ next1 z j ≠ Expr.testSection (next1 + i) := by
    intro j hj
    by_cases hjz : j ∈ z
    · obtain ⟨l, hl⟩ := List.getElem?_of_mem hjz
      rw [bindFresh_getElem τ next1 hnd hl] at hj
      cases hj
    · rw [bindFresh_not_mem τ next1 hjz] at hj
      have hs := hσ.like.subst_testSection hρ hj
      by_cases hjn : j < next
      · have hb := le_boundBelow σ hjn
        rw [hs] at hb
        simp only [Expr.testSection, Expr.nameBound] at hb
        omega
      · rw [hσ.dflt j (by omega)] at hs
        cases hs
  have hc := hgoal (bindFresh τ next1 z) hok (next1 + i) (by omega) hfresh
  obtain ⟨last0, hbad⟩ := forward_badForward τ hnd hn f hlive hmN hτlive hc
  exact ⟨last0, forward_exposes_top τ b p fs z hlen hf next1 last0 hbad⟩

theorem readLambdas_rigid_head {n : Nat} (σ : Nat → Expr n) {a0 c : Nat}
    (hσ : σ a0 = Expr.testSection c) (zs : List Nat) (hz : a0 ∉ zs) (args : List (Expr 0)) :
    readLambdas σ (args.foldl Expr.app (.atom (.rigid a0))) zs =
      readLambdas σ ((Expr.code .bot :: args).foldl Expr.app (.atom (.sec c))) zs := by
  induction zs generalizing n with
  | nil =>
    simp only [readLambdas, readRigids_foldl, List.foldl_cons]
    change (args.map _).foldl Expr.app (σ a0) = _
    rw [hσ]
    rfl
  | cons z zs ih =>
    simp only [List.mem_cons, not_or] at hz
    simp only [readLambdas]
    have hp : pushRigid σ z a0 = Expr.testSection c := by
      simp only [pushRigid, hz.1, ite_false, hσ]
      rfl
    rw [ih _ hp hz.2]

/-! ### Inspection cases -/

theorem MarkedHead.not_matches {a b : Nat} {h h' : Head} (hm : MarkedHead a h h') (hn : ¬ h.matches b) :
    h'.atom = some (.sec b) → h'.args.length ≠ h'.binders.length + 1 := by
  intro hs hl
  apply hn
  refine ⟨hm.atom ▸ hs, ?_⟩
  rw [hm.args.length_eq, hl, hm.binders]

theorem retract_fill_eq {m : Nat} (F : Frame m) (b : Nat) (x : Expr 0) (args : List (Expr 0))
    (σ : Nat → Expr m) :
    (Frame.insp F b 0 (args.map (fun y => y.readRigids σ))).fill (x.readRigids σ) =
      F.fill (((x :: args).foldl Expr.app (.atom (.retract b))).readRigids σ) := by
  simp only [Frame.fill, List.foldl_cons, readRigids_foldl]
  rfl

theorem case_mismatch {a next last b : Nat} {x : Expr 0} {args : List (Expr 0)} {h : Head}
    (sub : Exposes next x [] last h) (hnm : ¬ h.matches b) (ih : ExposesMotive a next x [] last h) :
    ExposesMotive a next (.atom (.retract b)) (x :: args) last .top := by
  intro t' xs' ht hxs hlt hls ha
  rw [ht.atom_inv]
  rcases hxs with _ | ⟨hx, hxs⟩
  rename_i x' args'
  obtain ⟨_, h', hm, hbare, hl⟩ := ih _ [] hx .nil hls.head (.nil _) ha
  have hb : b < last := by
    cases hlt with
    | atom _ hb => exact Nat.lt_of_lt_of_le hb sub.advance
  have key : ∀ {m0 : Nat} (F : Frame m0) (σ : Nat → Expr m0), ReadOK σ next last →
      ∀ argsF, Less (.code .top) ((Frame.insp F b 0 argsF).fill (x'.readRigids σ)) := by
    intro m0 F σ hσ argsF
    refine (top_le_insp F b argsF (h'.readback σ) 0
      (fun ρ next1 _ hρ => reject_top_open hσ h' b hbare (hm.not_matches hnm) ?_ ρ hρ next1)).trans ?_
    · intro i _ _ hσi
      have := hσ.ts i b hσi
      omega
    · exact hl (k := 0) F b argsF σ hσ
  have hlive : LiveAt next ((x' :: args').foldl Expr.app (.atom (.retract b))) :=
    LiveStack.foldl hlt ((MarkedStack.live (.cons hx hxs) hls ha))
  refine ⟨?_, .top, MarkedHead.refl a _, (fun c hc => by cases hc), ?_⟩
  · have h₁ := key Frame.nil readId (readId_ok next last) args'
    rw [Expr.readRigids_readId] at h₁
    exact topGoal_of_less_top hlive h₁
  · intro m k outer b₀ fargs σ hσ
    refine (contextual_le_top _).trans ?_
    have h₁ := key (Frame.insp outer b₀ k fargs) σ hσ (args'.map (fun y => y.readRigids σ))
    rw [retract_fill_eq] at h₁
    exact h₁

theorem case_payload {a next mid last b : Nat} {x : Expr 0} {args : List (Expr 0)} {z : List Nat}
    {p : Expr 0} {fs : List (Expr 0)} {h : Head}
    (sub1 : Exposes next x [] mid ⟨z, some (.sec b), p :: fs⟩) (hlen : fs.length = z.length)
    (sub2 : Exposes mid (p.round z) args last h)
    (ih1 : ExposesMotive a next x [] mid ⟨z, some (.sec b), p :: fs⟩)
    (ih2 : ExposesMotive a mid (p.round z) args last h) :
    ExposesMotive a next (.atom (.retract b)) (x :: args) last h := by
  intro t' xs' ht hxs hlt hls ha
  rw [ht.atom_inv]
  rcases hxs with _ | ⟨hx, hxs⟩
  rename_i x' args'
  obtain ⟨_, h1', hm1, _, hl1⟩ := ih1 _ [] hx .nil hls.head (.nil _) ha
  rcases h1' with ⟨z1, a1, args1⟩
  obtain ⟨hz1, ha1, hargs1⟩ := hm1
  simp only at hz1 ha1 hargs1
  subst z1 a1
  obtain ⟨p', fs', rfl, hp, hfs⟩ : ∃ p' fs', args1 = p' :: fs' ∧ Marked a p p' ∧ MarkedStack a fs fs' := by
    cases hargs1 with
    | cons hp hfs => exact ⟨_, _, rfl, hp, hfs⟩
  have hs1 := sub1.live hls.head (.nil _)
  have hlen' : fs'.length = z.length := hfs.length_eq ▸ hlen
  obtain ⟨htop2, h2', hm2, hbare2, hl2⟩ := ih2 (p'.round z) args' (hp.round z) hxs
    (hs1.args.head.round z) (hls.tail.weaken hs1.advance) (by have := hs1.advance; omega)
  have hpay {n : Nat} (σ : Nat → Expr n) := retract_readback_payload b σ z p' fs' hlen'
  refine ⟨?_, h2', hm2, hbare2, ?_⟩
  · have hlive2 : LiveAt mid (args'.foldl Expr.app (p'.round z)) :=
      LiveStack.foldl ((hp.live hs1.args.head (by have := hs1.advance; omega)).round z)
        (MarkedStack.live hxs (hls.tail.weaken hs1.advance) (by have := hs1.advance; omega))
    have hobs := observes_of_topGoal hlive2 htop2
    have l1 := (hpay readId).foldl_app args'
    rw [Expr.readRigids_readId] at l1
    have l2 := hl1 (k := 0) Frame.nil b args' readId (readId_ok next mid)
    rw [Expr.readRigids_readId] at l2
    have hlive : LiveAt next ((x' :: args').foldl Expr.app (.atom (.retract b))) :=
      LiveStack.foldl hlt ((MarkedStack.live (.cons hx hxs) hls ha))
    exact topGoal_of_observes hlive ((l1.trans l2).observes hobs)
  · intro m k outer b₀ fargs σ hσ
    have l0 := hl2 outer b₀ fargs σ (hσ.lower hs1.advance le_rfl)
    have l1 : Less ((Frame.insp outer b₀ k fargs).fill ((args'.foldl Expr.app (p'.round z)).readRigids σ))
        ((Frame.insp outer b₀ k fargs).fill ((args'.map (fun y => y.readRigids σ)).foldl Expr.app
          ((Expr.atom (.retract b)).app ((⟨z, some (.sec b), p' :: fs'⟩ : Head).readback σ)))) := by
      apply Frame.less_fill
      rw [readRigids_foldl]
      exact (hpay σ).foldl_app _
    have l2 := hl1 (k := 0) (Frame.insp outer b₀ k fargs) b (args'.map (fun y => y.readRigids σ)) σ
      (hσ.lower le_rfl sub2.advance)
    rw [retract_fill_eq] at l2
    exact (l0.trans l1).trans l2

theorem case_forwarding {a next mid last b : Nat} {x : Expr 0} {args : List (Expr 0)} {z : List Nat}
    {p : Expr 0} {fs : List (Expr 0)} {i : Nat} {arg : Expr 0} {name : Nat}
    (sub1 : Exposes next x [] mid ⟨z, some (.sec b), p :: fs⟩) (hlen : fs.length = z.length)
    (hf : fs[i]? = some arg) (hn : z[i]? = some name)
    (ih1 : ExposesMotive a next x [] mid ⟨z, some (.sec b), p :: fs⟩)
    (ih2 : ForwardMotive a mid (arg.round (z.filter (· != name))) name last) (hml : mid ≤ last) :
    ExposesMotive a next (.atom (.retract b)) (x :: args) last .top := by
  intro t' xs' ht hxs hlt hls ha
  rw [ht.atom_inv]
  rcases hxs with _ | ⟨hx, hxs⟩
  rename_i x' args'
  obtain ⟨_, h1', hm1, _, hl1⟩ := ih1 _ [] hx .nil hls.head (.nil _) ha
  rcases h1' with ⟨z1, a1, args1⟩
  obtain ⟨hz1, ha1, hargs1⟩ := hm1
  simp only at hz1 ha1 hargs1
  subst z1 a1
  obtain ⟨p', fs', rfl, hp, hfs⟩ : ∃ p' fs', args1 = p' :: fs' ∧ Marked a p p' ∧ MarkedStack a fs fs' := by
    cases hargs1 with
    | cons hp hfs => exact ⟨_, _, rfl, hp, hfs⟩
  have hs1 := sub1.live hls.head (.nil _)
  have hnd := sub1.binders_nodup hls.head (.nil _)
  have hlen' : fs'.length = z.length := hfs.length_eq ▸ hlen
  have hz : ∀ y ∈ z, y < mid := fun y hy => (hs1.fresh y hy).2
  have hnm : next ≤ mid := hs1.advance
  obtain ⟨arg', hf', harg⟩ := hfs.getElem? hf
  have hargl : LiveAt mid arg := hs1.args.tail arg (List.mem_of_getElem? hf)
  have hname : name < mid := hz name (List.mem_of_getElem? hn)
  have hgoal := ih2 _ (harg.round _) (hargl.round _) (by omega) hname
  have hlive' : LiveAt mid arg' := harg.live hargl (by omega)
  have key : ∀ {m0 : Nat} (F : Frame m0) (σ : Nat → Expr m0), ReadOK σ next last →
      ∀ argsF, Less (.code .top) ((Frame.insp F b 0 argsF).fill (x'.readRigids σ)) := by
    intro m0 F σ hσ argsF
    refine (top_le_insp F b argsF ((⟨z, some (.sec b), p' :: fs'⟩ : Head).readback σ)
      (openBound σ next mid last)
      (fun ρ next1 hN hρ => forward_top_open hσ hnm b z hnd hz p' fs' hlen' hf' hn hlive' hgoal
        ρ next1 hN hρ)).trans ?_
    exact hl1 (k := 0) F b argsF σ (hσ.lower le_rfl hml)
  have hlive : LiveAt next ((x' :: args').foldl Expr.app (.atom (.retract b))) :=
    LiveStack.foldl hlt ((MarkedStack.live (.cons hx hxs) hls ha))
  refine ⟨?_, .top, MarkedHead.refl a _, (fun c hc => by cases hc), ?_⟩
  · have h₁ := key Frame.nil readId (readId_ok next last) args'
    rw [Expr.readRigids_readId] at h₁
    exact topGoal_of_less_top hlive h₁
  · intro m k outer b₀ fargs σ hσ
    refine (contextual_le_top _).trans ?_
    have h₁ := key (Frame.insp outer b₀ k fargs) σ hσ (args'.map (fun y => y.readRigids σ))
    rw [retract_fill_eq] at h₁
    exact h₁

/-! ### Forwarding cases -/

theorem ReadOK.update_testSection {σ : Nat → Expr 0} {next last : Nat} (hσ : ReadOK σ next last)
    {a0 c : Nat} (ha0 : a0 < next) (hc : last ≤ c) :
    ReadOK (Function.update σ a0 (Expr.testSection c)) next last := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = a0
    · subst hj
      rw [Function.update_self]
      exact Or.inr (Or.inr ⟨c, rfl⟩)
    · rw [Function.update_of_ne hj]
      exact hσ.like j
  · intro j c' hj
    by_cases hja : j = a0
    · subst hja
      rw [Function.update_self] at hj
      simp only [Expr.testSection, Expr.app.injEq, Expr.atom.injEq, Atom.sec.injEq] at hj
      omega
    · rw [Function.update_of_ne hja] at hj
      exact hσ.ts j c' hj
  · intro j hj
    have hja : j ≠ a0 := by omega
    rw [Function.update_of_ne hja]
    exact hσ.dflt j hj

theorem case_bf_mismatch {a next last a0 : Nat} {t : Expr 0} {h : Head}
    (sub : Exposes next t [] last h)
    (hbad : h.atom ≠ some (.rigid a0) ∨ h.args.length ≠ h.binders.length)
    (ih : ExposesMotive a next t [] last h) :
    ForwardMotive a next t a0 last := by
  intro t' ht hlt ha ha0 σ hσ c hc hfresh
  obtain ⟨_, h', hm, hbare, hl⟩ := ih t' [] ht .nil hlt (.nil _) ha
  have hσc := hσ.update_testSection ha0 hc
  have hs := sub.live hlt (.nil _)
  refine (top_le_insp Frame.nil c [] (h'.readback (Function.update σ a0 (Expr.testSection c))) 0
    (fun ρ next1 _ hρ => reject_top_open hσc h' c hbare ?_ ?_ ρ hρ next1)).trans ?_
  · intro hs' _
    have := hs.atom (.sec c) (hm.atom ▸ hs')
    simp only [Atom.index] at this
    omega
  · intro i hi _ hσi
    by_cases hia : i = a0
    · subst hia
      rcases hbad with hb | hb
      · exact absurd (hm.atom ▸ hi) hb
      · rw [← hm.args.length_eq, hm.binders]
        exact hb
    · rw [Function.update_of_ne hia] at hσi
      exact absurd hσi (hfresh i)
  · exact hl Frame.nil c [] _ hσc

theorem case_bf_field {a next mid last a0 : Nat} {t : Expr 0} {h : Head} {i : Nat} {arg : Expr 0}
    {name : Nat} (sub : Exposes next t [] mid h) (hat : h.atom = some (.rigid a0))
    (hlen : h.args.length = h.binders.length) (harg : h.args[i]? = some arg)
    (hn : h.binders[i]? = some name) (hml : mid ≤ last)
    (ih1 : ExposesMotive a next t [] mid h)
    (ih2 : ForwardMotive a mid (arg.round (h.binders.filter (· != name))) name last) :
    ForwardMotive a next t a0 last := by
  intro t' ht hlt ha ha0 σ hσ c hc hfresh
  obtain ⟨_, h', hm, _, hl⟩ := ih1 t' [] ht .nil hlt (.nil _) ha
  have hσc := hσ.update_testSection ha0 hc
  have hs := sub.live hlt (.nil _)
  have hnd := sub.binders_nodup hlt (.nil _)
  rcases h' with ⟨z1, a1, args'⟩
  obtain ⟨hz1, ha1, hargs⟩ := hm
  simp only at hz1 ha1 hargs
  subst z1 a1
  have hz : ∀ y ∈ h.binders, y < mid := fun y hy => (hs.fresh y hy).2
  have ha0z : a0 ∉ h.binders := fun hm => by have := (hs.fresh a0 hm).1; omega
  have hnm : next ≤ mid := hs.advance
  obtain ⟨arg', hf', harg'⟩ := hargs.getElem? harg
  have hargl : LiveAt mid arg := hs.args arg (List.mem_of_getElem? harg)
  have hname : name < mid := hz name (List.mem_of_getElem? hn)
  have hgoal := ih2 _ (harg'.round _) (hargl.round _) (by omega) hname
  have hlive' : LiveAt mid arg' := harg'.live hargl (by omega)
  have hlen' : args'.length = h.binders.length := hargs.length_eq ▸ hlen
  have hconv : (⟨h.binders, h.atom, args'⟩ : Head).readback (Function.update σ a0 (Expr.testSection c)) =
      readLambdas (Function.update σ a0 (Expr.testSection c))
        ((Expr.code .bot :: args').foldl Expr.app (.atom (.sec c))) h.binders := by
    rw [Head.readback, Head.term, hat]
    exact readLambdas_rigid_head _ (Function.update_self _ _ _) _ ha0z _
  refine (top_le_insp Frame.nil c [] _ (openBound (Function.update σ a0 (Expr.testSection c)) next mid last)
    (fun ρ next1 hN hρ => ?_)).trans (hl Frame.nil c [] _ (hσc.lower le_rfl hml))
  rw [hconv]
  exact forward_top_open hσc hnm c h.binders hnd hz (.code .bot) args' hlen' hf' hn hlive' hgoal
    ρ next1 hN hρ

end Hstar.GenericABind
