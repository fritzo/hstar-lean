module

import Hstar.GenericABind.Relabel
public import Hstar.GenericABind.ScopedReadback
import Hstar.GenericABind.Frames
import Hstar.GenericABind.Projection

/-! Forwarding defects in an instantiated readback. A matching section
spine whose field carries a finite forwarding defect is rejected by its
retraction, after the spine's binders are opened with fresh names. -/

@[expose] public section

namespace Hstar.GenericABind

/-- Fresh names `next, next + 1, …`, one for each listed binder. -/
def freshNames (next : Nat) : List Nat → List Nat
  | [] => []
  | _ :: zs => next :: freshNames (next + 1) zs

/-- Bind the listed names to consecutive fresh rigid names. -/
def bindFresh (τ : Nat → Expr 0) (next : Nat) : List Nat → Nat → Expr 0
  | [] => τ
  | z :: zs => bindFresh (Function.update τ z (.atom (.rigid next))) (next + 1) zs

theorem freshNames_length (next : Nat) (zs : List Nat) : (freshNames next zs).length = zs.length := by
  induction zs generalizing next with
  | nil => rfl
  | cons _ zs ih => simp [freshNames, ih]

theorem freshNames_getElem? (next : Nat) (zs : List Nat) {i : Nat} (hi : i < zs.length) :
    (freshNames next zs)[i]? = some (next + i) := by
  induction zs generalizing next i with
  | nil => simp at hi
  | cons _ zs ih =>
    cases i with
    | zero => simp [freshNames]
    | succ i =>
      simp only [freshNames, List.getElem?_cons_succ]
      rw [ih (next + 1) (by simpa using hi)]
      congr 1
      omega

theorem mem_freshNames {next x : Nat} {zs : List Nat} :
    x ∈ freshNames next zs ↔ next ≤ x ∧ x < next + zs.length := by
  induction zs generalizing next with
  | nil => simp [freshNames]
  | cons _ zs ih =>
    simp only [freshNames, List.mem_cons, ih, List.length_cons]
    omega

theorem bindFresh_not_mem (τ : Nat → Expr 0) (next : Nat) {zs : List Nat} {j : Nat} (hj : j ∉ zs) :
    bindFresh τ next zs j = τ j := by
  induction zs generalizing τ next with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.mem_cons, not_or] at hj
    simp only [bindFresh]
    rw [ih _ _ hj.2, Function.update_of_ne hj.1]

theorem bindFresh_getElem (τ : Nat → Expr 0) (next : Nat) {zs : List Nat} (hnd : zs.Nodup)
    {i z : Nat} (hz : zs[i]? = some z) : bindFresh τ next zs z = .atom (.rigid (next + i)) := by
  induction zs generalizing τ next i with
  | nil => simp at hz
  | cons z' zs ih =>
    have hnd' := List.nodup_cons.mp hnd
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hz
      subst hz
      simp only [bindFresh]
      rw [bindFresh_not_mem _ _ hnd'.1, Function.update_self]
      rfl
    | succ i =>
      simp only [List.getElem?_cons_succ] at hz
      simp only [bindFresh]
      rw [ih _ _ hnd'.2 hz]
      congr 2
      omega

theorem pushRigid_beta_closed (τ : Nat → Expr 0) (z next : Nat) :
    (fun i => (pushRigid τ z i).subst (fun _ : Fin 1 => (.atom (.rigid next) : Expr 0))) =
      Function.update τ z (.atom (.rigid next)) := by
  funext i
  by_cases hi : i = z
  · subst hi
    simp [pushRigid, Expr.subst]
  · simp only [pushRigid, hi, ite_false, Function.update_of_ne hi]
    rw [Expr.subst_after_rename]
    have hid : (fun j : Fin 0 => ((fun _ : Fin 1 => (.atom (.rigid next) : Expr 0)) j.succ)) = Expr.var :=
      funext (fun j => Fin.elim0 j)
    rw [hid, Expr.subst_identity]

/-- Opening an instantiated readback whose head is not rigid. -/
theorem readLambdas_closed_exposes (τ : Nat → Expr 0) (x : Atom) (hx : ∀ i, x ≠ .rigid i)
    (args : List (Expr 0)) (hbare : ∀ b, x = .retract b → args = []) (zs : List Nat) (next : Nat) :
    Exposes next (readLambdas τ (args.foldl Expr.app (.atom x)) zs) [] (next + zs.length)
      ⟨freshNames next zs, some x, args.map (fun y => y.readRigids (bindFresh τ next zs))⟩ := by
  induction zs generalizing τ next with
  | nil =>
    simp only [readLambdas, readRigids_foldl, exposes_foldl_app, List.append_nil]
    have hatom : (Expr.atom x : Expr 0).readRigids τ = .atom x := by
      cases x with
      | rigid i => exact (hx i rfl).elim
      | retract | sec => rfl
    rw [hatom]
    refine Exposes.atom (fun b hb => ?_)
    rw [hbare b hb]
    rfl
  | cons z zs ih =>
    have hl : next + (z :: zs).length = next + 1 + zs.length := by simp; omega
    rw [hl]
    change Exposes next (readLambdas (pushRigid τ z) (args.foldl Expr.app (.atom x)) zs).lam [] _
      (Head.withBinder ⟨freshNames (next + 1) zs, some x,
        args.map (fun y => y.readRigids (bindFresh (Function.update τ z (.atom (.rigid next))) (next + 1) zs))⟩
        next)
    apply Exposes.lambda
    have he : (readLambdas (pushRigid τ z) (args.foldl Expr.app (.atom x)) zs).beta (.atom (.rigid next)) =
        readLambdas (Function.update τ z (.atom (.rigid next))) (args.foldl Expr.app (.atom x)) zs := by
      rw [Expr.beta, readLambdas_subst, pushRigid_beta_closed]
    rw [he]
    exact ih _ (next + 1)

/-- A finite forwarding defect in one field rejects the instantiated spine. -/
theorem forward_exposes_top (τ : Nat → Expr 0) (b : Nat) (p : Expr 0) (fs : List (Expr 0))
    (zs : List Nat) (hlen : fs.length = zs.length) {i : Nat} {f : Expr 0} (hf : fs[i]? = some f)
    (N last : Nat)
    (hbad : BadForward (N + zs.length)
      ((f.readRigids (bindFresh τ N zs)).round ((freshNames N zs).filter (· != N + i))) (N + i) last) :
    Exposes N ((Expr.atom (.retract b)).app
      (readLambdas τ ((p :: fs).foldl Expr.app (.atom (.sec b))) zs)) [] last .top := by
  have hi : i < zs.length := by
    rw [← hlen]
    exact (List.getElem?_eq_some_iff.mp hf).1
  apply Exposes.app
  apply Exposes.forwarding (i := i) (arg := f.readRigids (bindFresh τ N zs)) (name := N + i)
    (readLambdas_closed_exposes τ (.sec b) (fun _ h => by cases h) (p :: fs)
      (fun _ h => by cases h) zs N)
  · simp [freshNames_length, hlen]
  · rw [List.getElem?_map, hf]
    rfl
  · exact freshNames_getElem? N zs hi
  · exact hbad

theorem LiveAt.injectRigid {next n : Nat} {x : Expr n} (hx : LiveAt next x) {c : Nat} (hc : c < next) :
    LiveAt next (x.injectRigid c) := by
  induction hx with
  | var i => exact .var i
  | code c => exact .code c
  | atom y hy =>
    cases y with
    | rigid m =>
      simp only [Expr.injectRigid]
      split
      · exact .app (.atom _ hc) (.code _)
      · exact .atom _ hy
    | retract | sec => exact .atom _ hy
  | app _ _ hf hx => exact .app hf hx
  | join _ _ hf hx => exact .join hf hx
  | lam _ hb => exact .lam hb
  | bind _ hb => exact .bind hb

theorem LiveAt.replaceRigids {B M n : Nat} {u : Expr n} (hu : LiveAt B u) (hBM : B ≤ M)
    {σ : Nat → Expr n} (hσ : ∀ j, j < B → LiveAt M (σ j)) : LiveAt M (u.replaceRigids σ) := by
  induction hu with
  | var i => exact .var i
  | code c => exact .code c
  | atom y hy =>
    cases y with
    | rigid m => exact hσ m hy
    | retract | sec => exact .atom _ (by simp only [Atom.index] at hy ⊢; omega)
  | app _ _ hf hx => exact .app (hf hσ) (hx hσ)
  | join _ _ hf hx => exact .join (hf hσ) (hx hσ)
  | lam _ ih => exact .lam (ih (fun j hj => (hσ j hj).rename _))
  | bind _ ih => exact .bind (ih (fun j hj => ((hσ j hj).rename _).rename _))

theorem Expr.avoidsPair_replaceRigids {B c n : Nat} {u : Expr n} (hu : LiveAt B u) (hBc : B ≤ c)
    {σ : Nat → Expr n} (hσ : ∀ j, j < B → (σ j).avoidsPair c) : (u.replaceRigids σ).avoidsPair c := by
  induction hu with
  | var i => trivial
  | code => trivial
  | atom y hy =>
    cases y with
    | rigid m => exact hσ m hy
    | retract m | sec m =>
      change m ≠ c
      simp only [Atom.index] at hy
      omega
  | app _ _ hf hx | join _ _ hf hx => exact ⟨hf hσ, hx hσ⟩
  | lam _ ih => exact ih (fun j hj => Expr.avoidsPair_rename (hσ j hj) _)
  | bind _ ih => exact ih (fun j hj => Expr.avoidsPair_rename (Expr.avoidsPair_rename (hσ j hj) _) _)

/-- A contextual TOP for the fresh test section of `c` gives a finite
forwarding defect relative to the rigid name `c`. -/
theorem badForward_of_less_top {X : Expr 0} {c next : Nat} (hX : LiveAt next X) (hc : c < next)
    (hp : X.avoidsPair c)
    (h : Less (.code .top) ((Expr.atom (.retract c)).app (X.injectRigid c))) :
    ∃ last, BadForward next X c last := by
  have htop : Observes (.code .top) := ⟨_, _, .top⟩
  have hobs := h.observes htop
  have hlive : LiveAt next ((Expr.atom (.retract c)).app (X.injectRigid c)) :=
    .app (.atom _ hc) (hX.injectRigid hc)
  have hconv := converges_rebase (LiveAt.of_bound le_rfl) hlive hobs
  exact (fresh_section_test_iff hX hc hp).mp hconv

/-- The forwarding defect needed by `forward_exposes_top`, obtained from a
contextual TOP for the field with its own binder replaced by a fresh test
section. Names below `B` occur in the field; the instantiation `τ` maps them
below `N`. -/
theorem forward_badForward (τ : Nat → Expr 0) {zs : List Nat} (hnd : zs.Nodup) {i nm : Nat}
    (hnm : zs[i]? = some nm) (f : Expr 0) {B N : Nat} (hfB : LiveAt B f) (hBN : B ≤ N)
    (hτ : ∀ j, j < B → j ∉ zs → LiveAt N (τ j))
    (h : Less (.code .top) ((Expr.atom (.retract (N + i))).app
      ((f.round (zs.filter (· != nm))).readRigids
        (Function.update (bindFresh τ N zs) nm (Expr.testSection (N + i)))))) :
    ∃ last, BadForward (N + zs.length)
      ((f.readRigids (bindFresh τ N zs)).round ((freshNames N zs).filter (· != N + i))) (N + i) last := by
  have hi : i < zs.length := (List.getElem?_eq_some_iff.mp hnm).1
  let τf := bindFresh τ N zs
  let νx := (freshNames N zs).filter (· != N + i)
  let zx := zs.filter (· != nm)
  let X := (f.readRigids τf).round νx
  -- values of the fresh instantiation on names occurring in the field
  have hval (j : Nat) (hj : j < B) :
      ((τf j).round νx).injectRigid (N + i) =
        (if j ∈ zx then .code .top else Function.update τf nm (Expr.testSection (N + i)) j) := by
    by_cases hz : j ∈ zs
    · obtain ⟨l, hl⟩ := List.getElem?_of_mem hz
      have hτf : τf j = .atom (.rigid (N + l)) := bindFresh_getElem τ N hnd hl
      have hll : l < zs.length := (List.getElem?_eq_some_iff.mp hl).1
      by_cases hli : l = i
      · subst hli
        have hjn : j = nm := Option.some.inj (hl.symm.trans hnm)
        subst hjn
        have hnx : N + l ∉ νx := by simp [νx]
        have hnz : j ∉ zx := by simp [zx]
        simp only [hτf, Expr.round, hnx, ite_false, Expr.injectRigid, ite_true, hnz,
          Function.update_self]
      · have hjn : j ≠ nm := by
          intro he
          subst he
          exact hli ((hnd.getElem?_inj hll).mp (hl.trans hnm.symm))
        have hmx : N + l ∈ νx := by
          simp only [νx, List.mem_filter, mem_freshNames, bne_iff_ne, ne_eq]
          omega
        have hzx : j ∈ zx := by simp [zx, hz, hjn]
        simp only [hτf, Expr.round, hmx, ite_true, hzx]
        rfl
    · have hτj : τf j = τ j := bindFresh_not_mem τ N hz
      have hlive := hτ j hj hz
      have hzx : j ∉ zx := fun hm => hz (List.mem_filter.mp hm).1
      have hjn : j ≠ nm := fun he => hz (he ▸ List.mem_of_getElem? hnm)
      have hr : (τ j).round νx = τ j :=
        hlive.round_above νx (fun x hx => (mem_freshNames.mp (List.mem_filter.mp hx).1).1)
      have hinj : (τ j).injectRigid (N + i) = τ j :=
        (fresh_of_live (hlive.weaken (Nat.le_add_right N i))).2
      simp only [hτj, hr, hinj, hzx, ite_false, Function.update_of_ne hjn]
  have hXinj : X.injectRigid (N + i) = (f.round zx).readRigids
      (Function.update τf nm (Expr.testSection (N + i))) := by
    simp only [X, Expr.readRigids_round, Expr.readRigids_inject, Expr.round_readRigids]
    exact Expr.readRigids_congr_live hfB hval
  have hlen : N + i < N + zs.length := by omega
  have hτf_live (j : Nat) (hj : j < B) : LiveAt (N + zs.length) (τf j) := by
    by_cases hz : j ∈ zs
    · obtain ⟨l, hl⟩ := List.getElem?_of_mem hz
      have hll : l < zs.length := (List.getElem?_eq_some_iff.mp hl).1
      rw [show τf j = _ from bindFresh_getElem τ N hnd hl]
      exact .atom _ (by simp [Atom.index]; omega)
    · rw [show τf j = τ j from bindFresh_not_mem τ N hz]
      exact (hτ j hj hz).weaken (Nat.le_add_right _ _)
  have hXlive : LiveAt (N + zs.length) X :=
    ((hfB.rename _).replaceRigids (by omega) hτf_live).round νx
  have hXavoid : X.avoidsPair (N + i) := by
    apply Expr.avoidsPair_round
    apply Expr.avoidsPair_replaceRigids (hfB.rename _) (by omega)
    intro j hj
    by_cases hz : j ∈ zs
    · obtain ⟨l, hl⟩ := List.getElem?_of_mem hz
      rw [show τf j = _ from bindFresh_getElem τ N hnd hl]
      trivial
    · rw [show τf j = τ j from bindFresh_not_mem τ N hz]
      exact (fresh_of_live ((hτ j hj hz).weaken (Nat.le_add_right N i))).1
  apply badForward_of_less_top hXlive hlen hXavoid
  rw [hXinj]
  exact h

end Hstar.GenericABind
