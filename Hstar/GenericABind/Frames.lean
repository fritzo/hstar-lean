module

public import Hstar.GenericABind.ScopedReadback
import Hstar.GenericABind.Projection
import Hstar.GenericABind.Reducer

/-! Stacks of inspection frames. A frame stack is a closed context whose
hole lies in the operand of a nested sequence of retractions. When the
operand exposes a head that the innermost retraction rejects, the whole
stack exposes TOP. -/

@[expose] public section

namespace Hstar.GenericABind

/-- A closed context built from inspections and applications. An
inspection layer `r_b (λ^k [·]) args` binds `k` de Bruijn variables. -/
inductive Frame : Nat → Type where
  | nil : Frame 0
  | insp {n : Nat} (outer : Frame n) (b k : Nat) (args : List (Expr n)) : Frame (n + k)
  | app {n : Nat} (outer : Frame n) (args : List (Expr n)) : Frame n

def Frame.fill : {n : Nat} → Frame n → Expr n → Expr 0
  | _, .nil, x => x
  | _, .insp outer b k args, x =>
      outer.fill (args.foldl Expr.app ((Expr.atom (.retract b)).app (x.lamMany k)))
  | _, .app outer args, x => outer.fill (args.foldl Expr.app x)

theorem Frame.less_fill {n : Nat} (F : Frame n) :
    ∀ {x y : Expr n}, Less x y → Less (F.fill x) (F.fill y) := by
  induction F with
  | nil => exact fun h => h
  | insp outer b k args ih =>
    intro x y h
    exact ih (((Less.refl _).app h.lamMany).foldl_app args)
  | app outer args ih =>
    intro x y h
    exact ih (h.foldl_app args)

/-! ### Substitution under several lambdas -/

def Expr.liftMany {n m : Nat} (σ : Fin n → Expr m) : (k : Nat) → Fin (n + k) → Expr (m + k)
  | 0 => σ
  | k + 1 => Expr.liftSub (Expr.liftMany σ k)

theorem Expr.lamMany_subst {n m : Nat} (k : Nat) (t : Expr (n + k)) (σ : Fin n → Expr m) :
    (t.lamMany k).subst σ = (t.subst (Expr.liftMany σ k)).lamMany k := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih t.lam

theorem Expr.foldl_subst {n m : Nat} (f : Expr n) (xs : List (Expr n)) (σ : Fin n → Expr m) :
    (xs.foldl Expr.app f).subst σ = (xs.map (fun x => x.subst σ)).foldl Expr.app (f.subst σ) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (f.app x)

/-- The rigid names allocated when the leading `k` lambdas of a closed
spine are opened, outermost first. Index zero is the innermost binder. -/
def openNames (next : Nat) : (k : Nat) → Fin (0 + k) → Expr 0
  | 0 => fun i => Fin.elim0 i
  | k + 1 => Fin.cases (.atom (.rigid (next + k))) (openNames next k)

/-- An instantiation of de Bruijn variables by rigid names below `bound`. -/
def RigidInst {n : Nat} (σ : Fin n → Expr 0) (bound : Nat) : Prop :=
  ∀ i, ∃ m, m < bound ∧ σ i = .atom (.rigid m)

theorem RigidInst.mono {n : Nat} {σ : Fin n → Expr 0} {b c : Nat} (h : RigidInst σ b) (hbc : b ≤ c) :
    RigidInst σ c := fun i => by
  obtain ⟨m, hm, he⟩ := h i
  exact ⟨m, by omega, he⟩

theorem openNames_rigid (next k : Nat) : RigidInst (openNames next k) (next + k) := by
  induction k with
  | zero => exact fun i => Fin.elim0 i
  | succ k ih =>
    intro i
    refine Fin.cases ⟨next + k, by omega, rfl⟩ (fun j => ?_) i
    obtain ⟨m, hm, he⟩ := ih j
    exact ⟨m, by omega, by simpa [openNames] using he⟩

theorem liftMany_openNames_rigid {n : Nat} {σ : Fin n → Expr 0} {next : Nat} (hσ : RigidInst σ next) (k : Nat) :
    RigidInst (fun i => (Expr.liftMany σ k i).subst (openNames next k)) (next + k) := by
  induction k with
  | zero =>
    intro i
    obtain ⟨m, hm, he⟩ := hσ i
    exact ⟨m, by omega, by simp [Expr.liftMany, he, Expr.subst]⟩
  | succ k ih =>
    intro i
    refine Fin.cases ⟨next + k, by omega, rfl⟩ (fun j => ?_) i
    obtain ⟨m, hm, he⟩ := ih j
    refine ⟨m, by omega, ?_⟩
    change ((Expr.liftMany σ k j).rename Fin.succ).subst (openNames next (k + 1)) = _
    rw [Expr.subst_after_rename]
    exact he

private theorem Head.withBinder_ne_top (h : Head) (a : Nat) : h.withBinder a ≠ .top := by
  intro he
  have := congrArg Head.binders he
  simp [Head.withBinder, Head.top] at this

/-- A run ending in TOP does not open lambdas at its own level, so extra
pending arguments do not change it. -/
theorem Exposes.top_append {next last : Nat} {t : Expr 0} {xs : List (Expr 0)} {h : Head}
    (run : Exposes next t xs last h) (htop : h = .top) (ys : List (Expr 0)) :
    Exposes next t (xs ++ ys) last .top := by
  revert htop ys
  refine Exposes.rec
    (motive_1 := fun next t xs last h _ => h = .top → ∀ ys, Exposes next t (xs ++ ys) last .top)
    (motive_2 := fun _ _ _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  · intro _ _ _ ys; exact .top
  · intro _ _ _ _ he
    cases he
  · intro _ _ _ _ _ _ _ ih he ys; exact .app (ih he ys)
  · intro _ _ _ _ _ _ _ ih he ys; exact .codeApp (ih he ys)
  · intro _ _ _ _ _ _ _ _ ih he ys; exact .s (ih he ys)
  · intro _ _ _ _ _ _ _ ih he ys; exact .k (ih he ys)
  · intro _ _ _ _ _ _ ih he ys; exact .i (ih he ys)
  · intro _ _ _ _ _ _ _ _ ih he ys; exact .b (ih he ys)
  · intro _ _ _ _ _ _ _ ih he ys; exact .w (ih he ys)
  · intro _ _ _ _ _ _ _ ih he ys; exact .jLeft (ih he ys)
  · intro _ _ _ _ _ _ _ ih he ys; exact .jRight (ih he ys)
  · intro _ _ _ _ _ _ _ ih he ys; exact .joinLeft (ih he ys)
  · intro _ _ _ _ _ _ _ ih he ys; exact .joinRight (ih he ys)
  · intro _ _ _ _ h _ _ _ he
    exact (Head.withBinder_ne_top h _ he).elim
  · intro _ _ _ _ _ _ _ ih he ys; exact .beta (ih he ys)
  · intro _ _ _ h _ _ he
    exact (Head.withBinder_ne_top h _ he).elim
  · intro _ _ _ _ _ _ ih he ys; exact .bind (ih he ys)
  · intro _ _ _ _ _ _ hr hm _ _ ys; exact .mismatch hr hm
  · intro _ _ _ _ _ _ _ _ _ _ hr hlen _ _ ih he ys
    exact .payload hr hlen (ih he ys)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ hr hlen hf hn hb _ _ _ ys
    exact .forwarding hr hlen hf hn hb
  · intros; trivial
  · intros; trivial

/-- Opening `k` leading lambdas of a closed spine. -/
theorem exposes_lamMany {k : Nat} (t : Expr (0 + k)) {next last : Nat} {h : Head}
    (run : Exposes (next + k) (t.subst (openNames next k)) [] last h) :
    ∃ h', Exposes next (t.lamMany k) [] last h' ∧ h'.atom = h.atom ∧ h'.args = h.args ∧
      h'.binders.length = k + h.binders.length := by
  induction k generalizing h with
  | zero =>
    refine ⟨h, ?_, rfl, rfl, by simp⟩
    have he : t.subst (openNames next 0) = t := by
      have hid : openNames next 0 = Expr.var := funext (fun i => Fin.elim0 i)
      rw [hid, Expr.subst_identity]
    rw [he] at run
    exact run
  | succ k ih =>
    have hlam : Exposes (next + k) (t.lam.subst (openNames next k)) [] last (h.withBinder (next + k)) := by
      apply Exposes.lambda
      have he : (t.subst (Expr.liftSub (openNames next k))).beta (.atom (.rigid (next + k))) =
          t.subst (openNames next (k + 1)) := by
        rw [Expr.beta, Expr.subst_after_subst]
        congr 1
        funext i
        refine Fin.cases rfl (fun j => ?_) i
        change ((openNames next k j).rename Fin.succ).subst _ = openNames next (k + 1) j.succ
        obtain ⟨m, _, hm⟩ := openNames_rigid next k j
        simp only [openNames, Fin.cases_succ, hm]
        rfl
      change Exposes (next + k + 1) ((t.subst (Expr.liftSub (openNames next k))).beta _) [] last h
      rw [he]
      exact run
    obtain ⟨h', run', hatom, hargs, hlen⟩ := ih t.lam hlam
    refine ⟨h', run', hatom, hargs, ?_⟩
    rw [hlen]
    simp only [Head.withBinder, List.length_cons]
    omega

/-- If the hole exposes TOP under every rigid instantiation of the frame
variables by names below the supply, the whole frame stack exposes TOP. -/
theorem Frame.exposes_top {n : Nat} (F : Frame n) (N : Nat) :
    ∀ {W : Expr n}, (∀ (σ : Fin n → Expr 0) next, N ≤ next → RigidInst σ next →
        ∃ last, Exposes next (W.subst σ) [] last .top) →
      ∀ next, N ≤ next → ∃ last, Exposes next (F.fill W) [] last .top := by
  induction F with
  | nil =>
    intro W hW next hN
    obtain ⟨last, run⟩ := hW (fun i => Fin.elim0 i) next hN (fun i => Fin.elim0 i)
    have he : W.subst (fun i => Fin.elim0 i) = W := by
      have hid : (fun i : Fin 0 => (Fin.elim0 i : Expr 0)) = Expr.var := funext (fun i => Fin.elim0 i)
      rw [hid, Expr.subst_identity]
    exact ⟨last, he ▸ run⟩
  | app outer args ih =>
    intro W hW next hN
    apply ih _ _ hN
    intro σ next hN hσ
    obtain ⟨last, run⟩ := hW σ next hN hσ
    refine ⟨last, ?_⟩
    rw [Expr.foldl_subst, exposes_foldl_app]
    simpa using run.top_append rfl (args.map (fun x => x.subst σ))
  | insp outer b k args ih =>
    intro W hW next hN
    apply ih _ _ hN
    intro σ next hN hσ
    let t := W.subst (Expr.liftMany σ k)
    obtain ⟨last, run⟩ := hW _ (next + k) (by omega) (liftMany_openNames_rigid hσ k)
    have run' : Exposes (next + k) (t.subst (openNames next k)) [] last .top := by
      simpa only [t, Expr.subst_after_subst] using run
    obtain ⟨h', ho, hatom, _, _⟩ := exposes_lamMany t run'
    refine ⟨last, ?_⟩
    rw [Expr.foldl_subst, exposes_foldl_app]
    apply Exposes.app
    apply Exposes.mismatch (h := h')
    · rw [Expr.lamMany_subst]
      exact ho
    · intro hm
      have := hm.1
      rw [hatom] at this
      cases this

/-- If the innermost inspection exposes TOP under every rigid
instantiation, so does the stack. -/
theorem Frame.insp_exposes_top {n : Nat} (outer : Frame n) (b k : Nat) (args : List (Expr n))
    (N : Nat) {W : Expr (n + k)}
    (hW : ∀ (σ : Fin n → Expr 0) next, N ≤ next → RigidInst σ next →
      ∃ last, Exposes next ((Expr.atom (.retract b)).app ((W.lamMany k).subst σ)) [] last .top) :
    ∀ next, N ≤ next → ∃ last, Exposes next ((Frame.insp outer b k args).fill W) [] last .top := by
  apply Frame.exposes_top outer N
  intro σ next hN hσ
  obtain ⟨last, run⟩ := hW σ next hN hσ
  refine ⟨last, ?_⟩
  rw [Expr.foldl_subst, exposes_foldl_app]
  simpa [Expr.subst] using run.top_append rfl (args.map (fun x => x.subst σ))

/-! ### Substitution and rounding commute with readback -/

theorem Expr.replaceRigids_rename_subst {p n m : Nat} (b : Expr p) (ι : Fin p → Fin n) (ι' : Fin p → Fin m)
    (σ : Nat → Expr n) (ρ : Fin n → Expr m) (h : ∀ j, ρ (ι j) = .var (ι' j)) :
    ((b.rename ι).replaceRigids σ).subst ρ = (b.rename ι').replaceRigids (fun i => (σ i).subst ρ) := by
  induction b generalizing n m with
  | var j => exact h j
  | code => rfl
  | atom x => cases x <;> rfl
  | app _ _ hf hx | join _ _ hf hx =>
    simp only [Expr.rename, Expr.replaceRigids, Expr.subst, hf ι ι' σ ρ h, hx ι ι' σ ρ h]
  | lam b ih =>
    simp only [Expr.rename, Expr.replaceRigids, Expr.subst]
    congr 1
    rw [ih (Expr.liftRen ι) (Expr.liftRen ι') _ (Expr.liftSub ρ)]
    · congr 1
      funext i
      rw [Expr.subst_after_rename, Expr.rename_after_subst]
      rfl
    · intro j
      refine Fin.cases rfl (fun j => ?_) j
      change (ρ (ι j)).rename Fin.succ = _
      rw [h j]
      rfl
  | bind b ih =>
    simp only [Expr.rename, Expr.replaceRigids, Expr.subst]
    congr 1
    rw [ih (Expr.liftRen (Expr.liftRen ι)) (Expr.liftRen (Expr.liftRen ι')) _
      (Expr.liftSub (Expr.liftSub ρ))]
    · congr 1
      funext i
      rw [Expr.subst_after_rename, Expr.subst_after_rename, Expr.rename_after_subst,
        Expr.rename_after_subst]
      rfl
    · intro j
      refine Fin.cases rfl (fun j => Fin.cases rfl (fun j => ?_) j) j
      change ((ρ (ι j)).rename Fin.succ).rename Fin.succ = _
      rw [h j]
      rfl

theorem Expr.readRigids_subst {n m : Nat} (t : Expr 0) (σ : Nat → Expr n) (ρ : Fin n → Expr m) :
    (t.readRigids σ).subst ρ = t.readRigids (fun i => (σ i).subst ρ) :=
  Expr.replaceRigids_rename_subst t Fin.elim0 Fin.elim0 σ ρ (fun j => Fin.elim0 j)

theorem readLambdas_subst {n m : Nat} (σ : Nat → Expr n) (t : Expr 0) (zs : List Nat)
    (ρ : Fin n → Expr m) :
    (readLambdas σ t zs).subst ρ = readLambdas (fun i => (σ i).subst ρ) t zs := by
  induction zs generalizing n m with
  | nil => exact Expr.readRigids_subst t σ ρ
  | cons z zs ih =>
    simp only [readLambdas, Expr.subst]
    rw [ih]
    congr 2
    funext i
    by_cases hi : i = z
    · simp [pushRigid, hi, Expr.subst, Expr.liftSub]
    · simp only [pushRigid, hi, ite_false]
      rw [Expr.subst_after_rename, Expr.rename_after_subst]
      rfl

theorem Expr.replaceRigids_round {n : Nat} (u : Expr n) (σ : Nat → Expr n) (ns : List Nat) :
    (u.replaceRigids σ).round ns = u.replaceRigids (fun i => (σ i).round ns) := by
  induction u with
  | var | code => rfl
  | atom x => cases x <;> rfl
  | app _ _ hf hx | join _ _ hf hx => simp only [Expr.replaceRigids, Expr.round, hf, hx]
  | lam b ih =>
    simp only [Expr.replaceRigids, Expr.round, ih]
    congr 2
    funext i
    rw [Expr.round_rename]
  | bind b ih =>
    simp only [Expr.replaceRigids, Expr.round, ih]
    congr 2
    funext i
    rw [Expr.round_rename, Expr.round_rename]

theorem Expr.readRigids_round (t : Expr 0) {n : Nat} (σ : Nat → Expr n) (ns : List Nat) :
    (t.readRigids σ).round ns = t.readRigids (fun i => (σ i).round ns) :=
  Expr.replaceRigids_round _ σ ns

theorem Expr.round_replaceRigids {n : Nat} (u : Expr n) (σ : Nat → Expr n) (ns : List Nat) :
    (u.round ns).replaceRigids σ = u.replaceRigids (fun i => if i ∈ ns then .code .top else σ i) := by
  induction u with
  | var | code => rfl
  | atom x =>
    cases x with
    | rigid i =>
      by_cases hi : i ∈ ns <;> simp [Expr.round, Expr.replaceRigids, hi]
    | retract | sec => rfl
  | app _ _ hf hx | join _ _ hf hx => simp only [Expr.replaceRigids, Expr.round, hf, hx]
  | lam b ih =>
    simp only [Expr.replaceRigids, Expr.round, ih]
    congr 2
    funext i
    split <;> rfl
  | bind b ih =>
    simp only [Expr.replaceRigids, Expr.round, ih]
    congr 2
    funext i
    split <;> rfl

theorem Expr.round_readRigids (t : Expr 0) {n : Nat} (σ : Nat → Expr n) (ns : List Nat) :
    (t.round ns).readRigids σ = t.readRigids (fun i => if i ∈ ns then .code .top else σ i) := by
  rw [Expr.readRigids, ← Expr.round_rename, Expr.round_replaceRigids]
  rfl

theorem Expr.replaceRigids_inject {n : Nat} (u : Expr n) (σ : Nat → Expr n) (c : Nat) :
    (u.replaceRigids σ).injectRigid c = u.replaceRigids (fun i => (σ i).injectRigid c) := by
  induction u with
  | var | code => rfl
  | atom x => cases x <;> rfl
  | app _ _ hf hx | join _ _ hf hx => simp only [Expr.replaceRigids, Expr.injectRigid, hf, hx]
  | lam b ih =>
    simp only [Expr.replaceRigids, Expr.injectRigid, ih]
    congr 2
    funext i
    rw [Expr.injectRigid_rename]
  | bind b ih =>
    simp only [Expr.replaceRigids, Expr.injectRigid, ih]
    congr 2
    funext i
    rw [Expr.injectRigid_rename, Expr.injectRigid_rename]

theorem Expr.readRigids_inject (t : Expr 0) {n : Nat} (σ : Nat → Expr n) (c : Nat) :
    (t.readRigids σ).injectRigid c = t.readRigids (fun i => (σ i).injectRigid c) :=
  Expr.replaceRigids_inject _ σ c

theorem Expr.replaceRigids_congr_live {B n : Nat} {u : Expr n} (hu : LiveAt B u) {σ σ' : Nat → Expr n}
    (h : ∀ i, i < B → σ i = σ' i) : u.replaceRigids σ = u.replaceRigids σ' := by
  induction hu with
  | var | code => rfl
  | atom x hx =>
    cases x with
    | rigid i => exact h i hx
    | retract | sec => rfl
  | app _ _ hf hx | join _ _ hf hx => simp only [Expr.replaceRigids, hf h, hx h]
  | lam _ ih =>
    simp only [Expr.replaceRigids]
    rw [ih (fun i hi => by rw [h i hi])]
  | bind _ ih =>
    simp only [Expr.replaceRigids]
    rw [ih (fun i hi => by rw [h i hi])]

theorem Expr.readRigids_congr_live {B : Nat} {t : Expr 0} (ht : LiveAt B t) {n : Nat} {σ σ' : Nat → Expr n}
    (h : ∀ i, i < B → σ i = σ' i) : t.readRigids σ = t.readRigids σ' :=
  Expr.replaceRigids_congr_live (ht.rename _) h

/-! ### Running a readback inside a frame stack -/

/-- Rigid names are read back as frame variables, as themselves, or as
fresh test sections. -/
def RigidLike {n : Nat} (σ : Nat → Expr n) : Prop :=
  ∀ i, (∃ j, σ i = .var j) ∨ (∃ m, σ i = .atom (.rigid m)) ∨ (∃ c, σ i = Expr.testSection c)

theorem RigidLike.push {n : Nat} {σ : Nat → Expr n} (hσ : RigidLike σ) (z : Nat) :
    RigidLike (pushRigid σ z) := by
  intro i
  by_cases hi : i = z
  · exact Or.inl ⟨0, by simp [pushRigid, hi]⟩
  · rcases hσ i with ⟨j, hj⟩ | ⟨m, hm⟩ | ⟨c, hc⟩
    · exact Or.inl ⟨j.succ, by simp [pushRigid, hi, hj, Expr.rename]⟩
    · exact Or.inr (Or.inl ⟨m, by simp [pushRigid, hi, hm, Expr.rename]⟩)
    · exact Or.inr (Or.inr ⟨c, by simp [pushRigid, hi, hc, Expr.testSection, Expr.rename]⟩)

theorem RigidLike.push_testSection {n : Nat} {σ : Nat → Expr n} (hσ : RigidLike σ) {z i c : Nat}
    (h : pushRigid σ z i = Expr.testSection c) : i ≠ z ∧ σ i = Expr.testSection c := by
  by_cases hi : i = z
  · simp [pushRigid, hi, Expr.testSection] at h
  · refine ⟨hi, ?_⟩
    simp only [pushRigid, hi, ite_false] at h
    rcases hσ i with ⟨j, hj⟩ | ⟨m, hm⟩ | ⟨c', hc⟩
    · rw [hj] at h
      simp [Expr.rename, Expr.testSection] at h
    · rw [hm] at h
      simp [Expr.rename, Expr.testSection] at h
    · rw [hc] at h
      simp only [Expr.testSection, Expr.rename, Expr.app.injEq, Expr.atom.injEq, Atom.sec.injEq] at h
      rw [hc, h.1]

/-- The head shape exposed by an instantiated readback. -/
def ReadbackShape {n : Nat} (σ : Nat → Expr n) (zs : List Nat) (atom : Option Atom) (len : Nat)
    (h : Head) : Prop :=
  h.binders.length = zs.length ∧
    ((h.atom = none ∧ atom = none) ∨
      (∃ x, atom = some x ∧ h.args.length = len ∧ ∀ b, h.atom = some (.sec b) → x = .sec b) ∨
      (∃ i c, atom = some (.rigid i) ∧ i ∉ zs ∧ σ i = Expr.testSection c ∧
        h.atom = some (.sec c) ∧ h.args.length = len + 1))

private theorem readRigids_atom_term {n : Nat} (σ : Nat → Expr n) (x : Atom) :
    (Expr.atom x : Expr 0).readRigids σ =
      match x with
      | .rigid i => σ i
      | .retract b => .atom (.retract b)
      | .sec b => .atom (.sec b) := by
  cases x <;> rfl

theorem readLambdas_exposes {n : Nat} (σ : Nat → Expr n) (hσ : RigidLike σ)
    (ρ : Fin n → Expr 0) {B : Nat} (hρ : RigidInst ρ B)
    (atom : Option Atom) (args : List (Expr 0)) (hbare : ∀ b, atom = some (.retract b) → args = [])
    (zs : List Nat) (next : Nat) :
    ∃ last h, Exposes next ((readLambdas σ (args.foldl Expr.app (atom.elim (.code .top) Expr.atom)) zs).subst ρ)
      [] last h ∧ ReadbackShape σ zs atom args.length h := by
  induction zs generalizing n next B with
  | nil =>
    simp only [readLambdas, readRigids_foldl, Expr.foldl_subst, exposes_foldl_app, List.append_nil,
      List.map_map]
    cases atom with
    | none =>
      exact ⟨next, .top, .top, rfl, Or.inl ⟨rfl, rfl⟩⟩
    | some x =>
      cases x with
      | rigid i =>
        simp only [Option.elim, readRigids_atom_term]
        let args' := args.map ((fun x => x.subst ρ) ∘ fun x => x.readRigids σ)
        have hl : args'.length = args.length := by simp [args']
        rcases hσ i with ⟨j, hj⟩ | ⟨m, hm⟩ | ⟨c, hc⟩
        · obtain ⟨m, _, hm⟩ := hρ j
          rw [hj]
          refine ⟨next, ⟨[], some (.rigid m), args'⟩, ?_, rfl, Or.inr (Or.inl ⟨_, rfl, hl, ?_⟩)⟩
          · change Exposes next (ρ j) _ _ _
            rw [hm]
            exact .atom (fun _ he => by cases he)
          · intro b hb
            cases hb
        · rw [hm]
          refine ⟨next, ⟨[], some (.rigid m), args'⟩, .atom (fun _ he => by cases he), rfl,
            Or.inr (Or.inl ⟨_, rfl, hl, ?_⟩)⟩
          intro b hb
          cases hb
        · rw [hc]
          refine ⟨next, ⟨[], some (.sec c), .code .bot :: args'⟩, .app (.atom (fun _ he => by cases he)), rfl,
            Or.inr (Or.inr ⟨i, c, rfl, by simp, hc, rfl, by simp [hl]⟩)⟩
      | retract b =>
        have hargs := hbare b rfl
        subst hargs
        exact ⟨next, ⟨[], some (.retract b), []⟩, .atom (fun _ _ => rfl), rfl,
          Or.inr (Or.inl ⟨_, rfl, rfl, fun _ hb => by cases hb⟩)⟩
      | sec b =>
        refine ⟨next, ⟨[], some (.sec b), _⟩, .atom (fun _ he => by cases he), rfl,
          Or.inr (Or.inl ⟨_, rfl, by simp, fun _ hb => by cases hb; rfl⟩)⟩
  | cons z zs ih =>
    let ρ' : Fin (n + 1) → Expr 0 := Fin.cases (.atom (.rigid next)) ρ
    have hρ' : RigidInst ρ' (max B (next + 1)) := fun i => Fin.cases ⟨next, by omega, rfl⟩
      (fun j => by obtain ⟨m, hm, he⟩ := hρ j; exact ⟨m, by omega, he⟩) i
    obtain ⟨last, h, run, hlen, hshape⟩ := ih (pushRigid σ z) (hσ.push z) ρ' hρ' (next + 1)
    refine ⟨last, h.withBinder next, ?_, by simp [Head.withBinder, hlen], ?_⟩
    · apply Exposes.lambda
      have he : ((readLambdas (pushRigid σ z) (args.foldl Expr.app (atom.elim (.code .top) Expr.atom)) zs).subst
          (Expr.liftSub ρ)).beta (.atom (.rigid next)) =
          (readLambdas (pushRigid σ z) (args.foldl Expr.app (atom.elim (.code .top) Expr.atom)) zs).subst ρ' := by
        rw [Expr.beta, Expr.subst_after_subst]
        congr 1
        funext i
        refine Fin.cases rfl (fun j => ?_) i
        change ((ρ j).rename Fin.succ).subst _ = ρ j
        obtain ⟨m, _, hm⟩ := hρ j
        rw [hm]
        rfl
      change Exposes (next + 1) ((readLambdas (pushRigid σ z) _ zs).subst (Expr.liftSub ρ) |>.beta _) [] last h
      rw [he]
      exact run
    · rcases hshape with h₁ | h₂ | ⟨i, c, hi, hz, hc, h₃, h₄⟩
      · exact Or.inl h₁
      · exact Or.inr (Or.inl h₂)
      · obtain ⟨hiz, hc'⟩ := hσ.push_testSection hc
        refine Or.inr (Or.inr ⟨i, c, hi, ?_, hc', h₃, h₄⟩)
        simp only [List.mem_cons, not_or]
        exact ⟨hiz, hz⟩

/-- An instantiated readback of a head rejected by `r_b` exposes a head
that `r_b` also rejects, provided no test section of `b` replaces its
rigid head with the matching arity. -/
theorem Head.readback_exposes_reject {n : Nat} (h : Head) (σ : Nat → Expr n) (hσ : RigidLike σ)
    (ρ : Fin n → Expr 0) {B : Nat} (hρ : RigidInst ρ B) (b : Nat)
    (hbare : ∀ c, h.atom = some (.retract c) → h.args = [])
    (hsec : h.atom = some (.sec b) → h.args.length ≠ h.binders.length + 1)
    (hts : ∀ i, h.atom = some (.rigid i) → i ∉ h.binders → σ i = Expr.testSection b →
      h.args.length ≠ h.binders.length)
    (next : Nat) :
    ∃ last h', Exposes next ((h.readback σ).subst ρ) [] last h' ∧ ¬ h'.matches b := by
  obtain ⟨last, h', run, hlen, hshape⟩ :=
    readLambdas_exposes σ hσ ρ hρ h.atom h.args hbare h.binders next
  refine ⟨last, h', run, ?_⟩
  rintro ⟨hat, har⟩
  rcases hshape with ⟨hn, _⟩ | ⟨x, hx, hl, hsb⟩ | ⟨i, c, hi, hz, hc, hat', hl⟩
  · rw [hat] at hn
    cases hn
  · have hxb := hsb b hat
    subst hxb
    exact hsec hx (by omega)
  · rw [hat] at hat'
    cases hat'
    exact hts i hi hz hc (by omega)

end Hstar.GenericABind
