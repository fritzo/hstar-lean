module

public import Hstar.GenericABind.Frames
public import Hstar.GenericABind.Marked

/-! Goals and per-step lemmas for the open unit law. A run of the source
program, in which marked positions hold the identity, is transferred to the
target program, in which they hold the unit function of one live pair. At
the top level the transfer is operational. Inside a stack of inspection
frames it is a contextual comparison of readbacks. A forwarding defect is
transferred through a fresh test section. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Behavior)
open Observation.Behavior

/-- Test sections used to read back rigid names lie beyond the run. -/
def TSBound {n : Nat} (σ : Nat → Expr n) (last : Nat) : Prop :=
  ∀ i c, σ i = Expr.testSection c → last ≤ c

/-- Names introduced after the start of the run are read as themselves. -/
def ReadDefault {n : Nat} (σ : Nat → Expr n) (next : Nat) : Prop :=
  ∀ i, next ≤ i → σ i = .atom (.rigid i)

structure ReadOK {n : Nat} (σ : Nat → Expr n) (next last : Nat) : Prop where
  like : RigidLike σ
  ts : TSBound σ last
  dflt : ReadDefault σ next

theorem ReadOK.lower {n : Nat} {σ : Nat → Expr n} {next mid last last' : Nat} (h : ReadOK σ next last)
    (hm : next ≤ mid) (hl : last' ≤ last) : ReadOK σ mid last' :=
  ⟨h.like, fun i c hc => Nat.le_trans hl (h.ts i c hc), fun i hi => h.dflt i (Nat.le_trans hm hi)⟩

theorem ReadOK.push {n : Nat} {σ : Nat → Expr n} {next last : Nat} (h : ReadOK σ next last) :
    ReadOK (pushRigid σ next) (next + 1) last := by
  refine ⟨h.like.push next, ?_, ?_⟩
  · intro i c hc
    exact h.ts i c (h.like.push_testSection hc).2
  · intro i hi
    have hne : i ≠ next := by omega
    simp only [pushRigid, hne, ite_false, h.dflt i (by omega)]
    rfl

/-- The operational goal at the top level. -/
def TopGoal (next : Nat) (t : Expr 0) (xs : List (Expr 0)) : Prop :=
  ∃ last h, Exposes next t xs last h

/-- The contextual goal inside a stack of inspection frames. -/
def InspGoal (a next last : Nat) (h : Head) (t : Expr 0) (xs : List (Expr 0)) : Prop :=
  ∃ h', MarkedHead a h h' ∧ (∀ c, h'.atom = some (.retract c) → h'.args = []) ∧
    ∀ {m k : Nat} (outer : Frame m) (b : Nat) (args : List (Expr m)) (σ : Nat → Expr (m + k)),
      ReadOK σ next last →
      Less ((Frame.insp outer b k args).fill (h'.readback σ))
        ((Frame.insp outer b k args).fill ((xs.foldl Expr.app t).readRigids σ))

/-- The goal for a forwarding defect. -/
def ForwardGoal (next last name : Nat) (t : Expr 0) : Prop :=
  ∀ σ : Nat → Expr 0, ReadOK σ next last → ∀ c, last ≤ c → (∀ i, σ i ≠ Expr.testSection c) →
    Less (.code .top) ((Expr.atom (.retract c)).app
      (t.readRigids (Function.update σ name (Expr.testSection c))))

def ExposesMotive (a next : Nat) (t : Expr 0) (xs : List (Expr 0)) (last : Nat) (h : Head) : Prop :=
  ∀ t' xs', Marked a t t' → MarkedStack a xs xs' → LiveAt next t → LiveStack next xs → a < next →
    TopGoal next t' xs' ∧ InspGoal a next last h t' xs'

def ForwardMotive (a next : Nat) (t : Expr 0) (name last : Nat) : Prop :=
  ∀ t', Marked a t t' → LiveAt next t → a < next → name < next → ForwardGoal next last name t'

/-! ### Inversion of marking -/

theorem Marked.app_inv {a : Nat} {f x t' : Expr 0} (h : Marked a (.app f x) t') :
    ∃ f' x', t' = .app f' x' ∧ Marked a f f' ∧ Marked a x x' := by
  cases h with
  | app hf hx => exact ⟨_, _, rfl, hf, hx⟩

theorem Marked.join_inv {a : Nat} {f x t' : Expr 0} (h : Marked a (.join f x) t') :
    ∃ f' x', t' = .join f' x' ∧ Marked a f f' ∧ Marked a x x' := by
  cases h with
  | join hf hx => exact ⟨_, _, rfl, hf, hx⟩

theorem Marked.code_inv {a : Nat} {c : Observation.Code} {t' : Expr 0} (h : Marked a (.code c) t') :
    t' = .code c := by
  cases h
  rfl

theorem Marked.atom_inv {a : Nat} {x : Atom} {t' : Expr 0} (h : Marked a (.atom x) t') :
    t' = .atom x := by
  cases h
  rfl

theorem Marked.bind_inv {a : Nat} {b : Expr 2} {t' : Expr 0} (h : Marked a (.bind b) t') :
    ∃ b', t' = .bind b' ∧ Marked a b b' := by
  cases h with
  | bind hb => exact ⟨_, rfl, hb⟩

theorem Marked.lam_inv {a : Nat} {b : Expr 1} {t' : Expr 0} (h : Marked a (.lam b) t') :
    (∃ b', t' = .lam b' ∧ Marked a b b') ∨ (b = .var 0 ∧ t' = unitAt a) := by
  cases h with
  | lam hb => exact Or.inl ⟨_, rfl, hb⟩
  | unit => exact Or.inr ⟨rfl, rfl⟩

/-! ### Distinct binders -/

theorem Exposes.binders_nodup {next last : Nat} {t : Expr 0} {xs : List (Expr 0)} {h : Head}
    (run : Exposes next t xs last h) (ht : LiveAt next t) (hx : LiveStack next xs) :
    h.binders.Nodup := by
  revert ht hx
  refine Exposes.rec
    (motive_1 := fun n t xs l h _ => LiveAt n t → LiveStack n xs → h.binders.Nodup)
    (motive_2 := fun _ _ _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  · intros; exact List.nodup_nil
  · intros; exact List.nodup_nil
  · intro _ _ _ _ _ _ _ ih ht hx
    cases ht with | app hf hx' => exact ih hf (.cons hx' hx)
  · intro _ _ _ _ _ _ _ ih _ hx
    exact ih (.code _) (.cons (.code _) hx)
  · intro _ _ _ _ _ _ _ _ ih _ hx
    exact ih (.app (.app hx.head hx.tail.tail.head) (.app hx.tail.head hx.tail.tail.head)) hx.tail.tail.tail
  · intro _ _ _ _ _ _ _ ih _ hx
    exact ih hx.head hx.tail.tail
  · intro _ _ _ _ _ _ ih _ hx
    exact ih hx.head hx.tail
  · intro _ _ _ _ _ _ _ _ ih _ hx
    exact ih (.app hx.head (.app hx.tail.head hx.tail.tail.head)) hx.tail.tail.tail
  · intro _ _ _ _ _ _ _ ih _ hx
    exact ih (.app (.app hx.head hx.tail.head) hx.tail.head) hx.tail.tail
  · intro _ _ _ _ _ _ _ ih _ hx
    exact ih hx.head hx.tail.tail
  · intro _ _ _ _ _ _ _ ih _ hx
    exact ih hx.tail.head hx.tail.tail
  · intro _ _ _ _ _ _ _ ih ht hx
    cases ht with | join hf _ => exact ih hf hx
  · intro _ _ _ _ _ _ _ ih ht hx
    cases ht with | join _ hf => exact ih hf hx
  · intro next c xs last h _ run ih _ hx
    have hx' : LiveStack (next + 1) (xs ++ [.atom (.rigid next)]) :=
      (hx.weaken (Nat.le_succ next)).append (.cons (.atom (.rigid next) (Nat.lt_succ_self _)) (.nil _))
    have hs := run.live (.code c) hx'
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih (.code c) hx'⟩
    have := (hs.fresh next hm).1
    omega
  · intro _ _ _ _ _ _ _ ih ht hx
    cases ht with | lam hb => exact ih (hb.beta hx.head) hx.tail
  · intro next _ _ _ run ih ht _
    cases ht with
    | lam hb =>
      have hl := (hb.weaken (Nat.le_succ next)).beta (.atom (.rigid next) (Nat.lt_succ_self _))
      have hs := run.live hl (.nil _)
      refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hl (.nil _)⟩
      have := (hs.fresh next hm).1
      omega
  · intro next _ _ _ _ _ ih ht hx
    cases ht with
    | bind hb => exact ih hb.openPair (hx.weaken (Nat.le_succ next))
  · intros; exact List.nodup_nil
  · intro _ _ _ _ _ _ _ _ _ _ exposed _ _ _ ih _ hx
    have ha := exposed.live hx.head (.nil _)
    exact ih (ha.args.head.round _) (hx.tail.weaken ha.advance)
  · intros; exact List.nodup_nil
  · intros; trivial
  · intros; trivial

/-! ### Transfer through an ordinary step -/

/-- An ordinary machine step changes the source and target terms in the
same way, and the target's readback can only grow. -/
theorem stepGoal {a next last : Nat} {h : Head} {t t₂ : Expr 0} {xs xs₂ : List (Expr 0)}
    (hrule : TopGoal next t₂ xs₂ → TopGoal next t xs)
    (hsem : ∀ atoms : Atom → Behavior, (∀ c, Algebra.Admissible (atoms (.retract c)) (atoms (.sec c))) →
      (xs₂.foldl Expr.app t₂).denote atoms Fin.elim0 ≤ (xs.foldl Expr.app t).denote atoms Fin.elim0)
    (ih : TopGoal next t₂ xs₂ ∧ InspGoal a next last h t₂ xs₂) :
    TopGoal next t xs ∧ InspGoal a next last h t xs := by
  refine ⟨hrule ih.1, ?_⟩
  obtain ⟨h', hm, hbare, hl⟩ := ih.2
  refine ⟨h', hm, hbare, ?_⟩
  intro m k outer b args σ hσ
  exact (hl outer b args σ hσ).trans ((Frame.insp outer b k args).less_fill (readRigids_le σ hsem))

end Hstar.GenericABind
