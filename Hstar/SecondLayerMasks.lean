module

public import Hstar.WideMasks
public import Hstar.RigidDepth

/-!
# Finite normalization through two arrow layers

For a fixed rigid input y, the value p₁ (s y) depends on its next argument
only through that argument's finite BOT spine. A rigid normal form for
this spine therefore gives a rigid normal form for the head application.
Structural normalization follows the original retraction tree. The width
exceeds that tree's weight, so every recursive BOT probe consumes all its
binders and supplies a rigid core. This yields an explicit finite normal
form and an exact Boolean admissibility test for the whole two-layer
masked composite. Arbitrary mask depth is not proved here.
-/

@[expose] public section

namespace Hstar

open Observation (Behavior)

def secondLayerValue {m : Nat} (width : Nat) (sec : Bohm 0) (y : Rigid m) : Bohm m :=
  (EtaProjection.oneLayerMask width).normalizer.cut (sec.runRigid Fin.elim0 [y])

theorem denote_secondLayerValue {m : Nat} (width : Nat) (sec : Bohm 0)
    (y : Rigid m) (target : Fin m → Behavior) :
    (secondLayerValue width sec y).denote target =
      Observation.Behavior.app (EtaProjection.oneLayerMask width).denote
        (Observation.Behavior.app (sec.denote Fin.elim0) (y.denote target)) := by
  rw [secondLayerValue, (EtaProjection.oneLayerMask width).normalizer.cut_correct,
    Bohm.denote_runRigid_closed]
  rfl

def secondLayerCore {m : Nat} (width : Nat) (sec : Bohm 0)
    (hs : sec.rootBinders ≤ width + 2) (y core : Rigid m) : Rigid m :=
  sec.runRigidRoot Fin.elim0
    (y :: Rigid.ignore width core :: List.replicate width .bot) (by
      simpa only [List.length_cons, List.length_replicate] using hs)

def secondLayerResult {m : Nat} (width : Nat) (sec : Bohm 0)
    (hs : sec.rootBinders ≤ width + 2) (y core : Rigid m) : Rigid m :=
  Rigid.ignore width (secondLayerCore width sec hs y core)

theorem denote_secondLayerCore {m : Nat} (width : Nat) (sec : Bohm 0)
    (hs : sec.rootBinders ≤ width + 2) (y core : Rigid m) (target : Fin m → Behavior) :
    (secondLayerCore width sec hs y core).denote target =
      Observation.Behavior.applyList
        (Observation.Behavior.app
          (Observation.Behavior.app (sec.denote Fin.elim0) (y.denote target))
          ((Rigid.ignore width core).denote target)) (List.replicate width ⊥) := by
  rw [secondLayerCore, Bohm.denote_runRigidRoot_closed]
  simp only [List.map_cons, List.map_replicate, Rigid.denote, Rigid.toBohm,
    Bohm.denote_bot, Observation.Behavior.applyList]

/-- A shared rigid core is chosen before quantifying over the target
environment. Only the finite BOT observation of the supplied argument is
needed; the argument itself need not already have a normal form. -/
theorem secondLayerResult_apply {m : Nat} (width : Nat) (sec : Bohm 0)
    (hs : sec.rootBinders ≤ width + 2) (y core : Rigid m) (target : Fin m → Behavior)
    (arg : Behavior)
    (ha : core.denote target = Observation.Behavior.applyList arg (List.replicate width ⊥)) :
    (secondLayerResult width sec hs y core).denote target =
      Observation.Behavior.app ((secondLayerValue width sec y).denote target) arg := by
  rw [denote_secondLayerValue, EtaProjection.oneLayerMask, EtaProjection.denote,
    Observation.Behavior.projectionArrow_apply, botMask_eq_ignore width arg core target ha]
  exact (botMask_eq_ignore width _ _ target
    (denote_secondLayerCore width sec hs y core target)).symm

/-- Keep the generated constant wrappers as ignored binders. Only this
outer lambda is active, independently of the base width. -/
def secondLayerLambdaNormal {m : Nat} (width : Nat) (sec : Bohm 0)
    (hs : sec.rootBinders ≤ width + 2) (y : Rigid m) : Bohm m :=
  .lam ((secondLayerResult width sec hs (y.rename Fin.succ)
    (.head 0 (List.replicate width .bot))).toBohm)

theorem denote_secondLayerLambdaNormal {m : Nat} (width : Nat) (sec : Bohm 0)
    (hs : sec.rootBinders ≤ width + 2) (y : Rigid m) (target : Fin m → Behavior) :
    (secondLayerLambdaNormal width sec hs y).denote target =
      (secondLayerValue width sec y).denote target := by
  apply Observation.Behavior.ext
  intro a
  rw [secondLayerLambdaNormal, Bohm.denote_lam_apply]
  have hc : (Rigid.head 0 (List.replicate width (Bohm.bot : Bohm (m + 1)))).denote (Fin.cases a target) =
      Observation.Behavior.applyList a (List.replicate width ⊥) := by
    rw [Rigid.denote_head]
    simp only [Fin.cases_zero, List.map_replicate, Bohm.denote_bot]
  change (secondLayerResult width sec hs (y.rename Fin.succ)
      (.head 0 (List.replicate width .bot))).denote (Fin.cases a target) =
    Observation.Behavior.app ((secondLayerValue width sec y).denote target) a
  rw [secondLayerResult_apply width sec hs (y.rename Fin.succ) _ (Fin.cases a target) a hc,
    denote_secondLayerValue, denote_secondLayerValue, Rigid.denote_rename y Fin.succ (Fin.cases a target)]
  rfl

theorem rigidDepth_secondLayerLambdaNormal {m : Nat} (width : Nat) (sec : Bohm 0)
    (hs : sec.rootBinders ≤ width + 2) (y : Rigid m) :
    (secondLayerLambdaNormal width sec hs y).rigidDepth = 1 := by
  simp only [secondLayerLambdaNormal, Bohm.rigidDepth, Rigid.rigidDepth_toBohm]

def secondLayerEnv {n m : Nat} (width : Nat) (sec : Bohm 0) (y : Rigid m)
    (env : Fin n → Option (Rigid m)) (target : Fin m → Behavior) : Fin n → Behavior :=
  fun i => match env i with
    | some v => v.denote target
    | none => (secondLayerValue width sec y).denote target

def secondLayerLift {n m : Nat} (env : Fin n → Option (Rigid m)) :
    Fin (n + 1) → Option (Rigid (m + 1)) :=
  Fin.cases (some (.head 0 [])) (fun i => (env i).map (Rigid.rename Fin.succ))

mutual

def Bohm.secondLayerNormal {n m : Nat} (t : Bohm n)
    (width : Nat) (sec : Bohm 0) (hs : sec.rootBinders ≤ width + 2)
    (h : t.weight < width) (y : Rigid m)
    (env : Fin n → Option (Rigid m)) (xs : List (Rigid m)) : Bohm m :=
  match t with
  | .bot => .bot
  | .top => .top
  | .join a b => .join
      (a.secondLayerNormal width sec hs (by change a.weight + b.weight + 1 < width at h; omega) y env xs)
      (b.secondLayerNormal width sec hs (by change a.weight + b.weight + 1 < width at h; omega) y env xs)
  | .lam b => match xs with
      | [] => .lam (b.secondLayerNormal width sec hs
          (by change b.weight + 1 < width at h; omega) (y.rename Fin.succ) (secondLayerLift env) [])
      | x :: rest => b.secondLayerNormal width sec hs
          (by change b.weight + 1 < width at h; omega) y (Fin.cases (some x) env) rest
  | .kon b => match xs with
      | [] => .kon (b.secondLayerNormal width sec hs
          (by change b.weight + 1 < width at h; omega) y env [])
      | _ :: rest => b.secondLayerNormal width sec hs
          (by change b.weight + 1 < width at h; omega) y env rest
  | .head v args =>
    have hc : args.weight < width := by change args.weight + 1 < width at h; omega
    match env v with
    | some f =>
      (f.apply (args.secondLayerArgs width sec hs hc y env ++ xs.map Rigid.toBohm)).toBohm
    | none => match args with
      | .nil => match xs with
          | [] => secondLayerLambdaNormal width sec hs y
          | x :: rest =>
            ((secondLayerResult width sec hs y (x.apply (List.replicate width .bot))).apply
              (rest.map Rigid.toBohm)).toBohm
      | .cons b bs =>
          have hb : b.weight < width := by change b.weight + bs.weight + 1 < width at hc; omega
          have ht : bs.weight < width := by change b.weight + bs.weight + 1 < width at hc; omega
          let core := b.secondLayerRoot width sec hs hb y env (List.replicate width .bot)
            (by simpa only [List.length_replicate] using b.rootBinders_le_weight.trans_lt hb)
          ((secondLayerResult width sec hs y core).apply
            (bs.secondLayerArgs width sec hs ht y env ++ xs.map Rigid.toBohm)).toBohm

def Bohm.secondLayerRoot {n m : Nat} (t : Bohm n)
    (width : Nat) (sec : Bohm 0) (hs : sec.rootBinders ≤ width + 2)
    (h : t.weight < width) (y : Rigid m)
    (env : Fin n → Option (Rigid m)) (xs : List (Rigid m))
    (hx : t.rootBinders < xs.length) : Rigid m :=
  match t with
  | .bot => .bot
  | .top => .top
  | .join a b => .join
      (a.secondLayerRoot width sec hs (by change a.weight + b.weight + 1 < width at h; omega) y env xs
        ((Nat.le_max_left _ _).trans_lt hx))
      (b.secondLayerRoot width sec hs (by change a.weight + b.weight + 1 < width at h; omega) y env xs
        ((Nat.le_max_right _ _).trans_lt hx))
  | .lam b => match xs with
      | [] => False.elim (by change b.rootBinders + 1 < 0 at hx; omega)
      | x :: rest => b.secondLayerRoot width sec hs
          (by change b.weight + 1 < width at h; omega) y (Fin.cases (some x) env) rest
          (by change b.rootBinders + 1 < rest.length + 1 at hx; omega)
  | .kon b => match xs with
      | [] => False.elim (by change b.rootBinders + 1 < 0 at hx; omega)
      | _ :: rest => b.secondLayerRoot width sec hs
          (by change b.weight + 1 < width at h; omega) y env rest
          (by change b.rootBinders + 1 < rest.length + 1 at hx; omega)
  | .head v args =>
    have hc : args.weight < width := by change args.weight + 1 < width at h; omega
    match env v with
    | some f => f.apply (args.secondLayerArgs width sec hs hc y env ++ xs.map Rigid.toBohm)
    | none => match args with
      | .nil => match xs with
          | [] => False.elim (by change 0 < 0 at hx; omega)
          | x :: rest =>
            (secondLayerResult width sec hs y (x.apply (List.replicate width .bot))).apply
              (rest.map Rigid.toBohm)
      | .cons b bs =>
          have hb : b.weight < width := by change b.weight + bs.weight + 1 < width at hc; omega
          have ht : bs.weight < width := by change b.weight + bs.weight + 1 < width at hc; omega
          let core := b.secondLayerRoot width sec hs hb y env (List.replicate width .bot)
            (by simpa only [List.length_replicate] using b.rootBinders_le_weight.trans_lt hb)
          (secondLayerResult width sec hs y core).apply
            (bs.secondLayerArgs width sec hs ht y env ++ xs.map Rigid.toBohm)

def BohmArgs.secondLayerArgs (width : Nat) (sec : Bohm 0) (hs : sec.rootBinders ≤ width + 2)
    {n m : Nat} (args : BohmArgs n) (h : args.weight < width) (y : Rigid m)
    (env : Fin n → Option (Rigid m)) : List (Bohm m) :=
  match args with
  | .nil => []
  | .cons b bs => b.secondLayerNormal width sec hs
      (by change b.weight + bs.weight + 1 < width at h; omega) y env [] ::
      bs.secondLayerArgs width sec hs (by change b.weight + bs.weight + 1 < width at h; omega) y env

end

theorem Bohm.toBohm_secondLayerRoot (width : Nat) (sec : Bohm 0)
    (hs : sec.rootBinders ≤ width + 2) {n m : Nat} (t : Bohm n) (h : t.weight < width)
    (y : Rigid m) (env : Fin n → Option (Rigid m)) (xs : List (Rigid m))
    (hx : t.rootBinders < xs.length) :
    (t.secondLayerRoot width sec hs h y env xs hx).toBohm =
      t.secondLayerNormal width sec hs h y env xs := by
  cases t with
  | bot | top => rfl
  | join a b =>
    exact congrArg₂ Bohm.join
      (Bohm.toBohm_secondLayerRoot width sec hs a
        (by change a.weight + b.weight + 1 < width at h; omega) y env xs
        ((Nat.le_max_left _ _).trans_lt hx))
      (Bohm.toBohm_secondLayerRoot width sec hs b
        (by change a.weight + b.weight + 1 < width at h; omega) y env xs
        ((Nat.le_max_right _ _).trans_lt hx))
  | lam b =>
    cases xs with
    | nil => change b.rootBinders + 1 < 0 at hx; omega
    | cons x xs =>
      exact Bohm.toBohm_secondLayerRoot width sec hs b
        (by change b.weight + 1 < width at h; omega) y (Fin.cases (some x) env) xs
        (by change b.rootBinders + 1 < xs.length + 1 at hx; omega)
  | kon b =>
    cases xs with
    | nil => change b.rootBinders + 1 < 0 at hx; omega
    | cons x xs =>
      exact Bohm.toBohm_secondLayerRoot width sec hs b
        (by change b.weight + 1 < width at h; omega) y env xs
        (by change b.rootBinders + 1 < xs.length + 1 at hx; omega)
  | head v args =>
    unfold Bohm.secondLayerRoot Bohm.secondLayerNormal
    cases hv : env v with
    | some f => rfl
    | none =>
      cases args with
      | cons b bs => rfl
      | nil =>
        cases xs with
        | nil => change 0 < 0 at hx; omega
        | cons x xs => rfl

theorem secondLayerEnv_cons {n m : Nat} (width : Nat) (sec : Bohm 0)
    (y x : Rigid m) (env : Fin n → Option (Rigid m)) (target : Fin m → Behavior) :
    secondLayerEnv width sec y (Fin.cases (some x) env) target =
      Fin.cases (x.denote target) (secondLayerEnv width sec y env target) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem secondLayerEnv_lift {n m : Nat} (width : Nat) (sec : Bohm 0)
    (y : Rigid m) (env : Fin n → Option (Rigid m)) (target : Fin m → Behavior) (x : Behavior) :
    secondLayerEnv width sec (y.rename Fin.succ) (secondLayerLift env) (Fin.cases x target) =
      Fin.cases x (secondLayerEnv width sec y env target) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact Rigid.denote_head 0 [] _
  · cases hj : env j with
    | some v =>
      simp only [secondLayerEnv, secondLayerLift, Fin.cases_succ, hj, Option.map]
      exact Rigid.denote_rename v Fin.succ (Fin.cases x target)
    | none =>
      simp only [secondLayerEnv, secondLayerLift, Fin.cases_succ, hj, Option.map]
      change (secondLayerValue width sec (y.rename Fin.succ)).denote (Fin.cases x target) =
        (secondLayerValue width sec y).denote target
      rw [denote_secondLayerValue, denote_secondLayerValue,
        Rigid.denote_rename y Fin.succ (Fin.cases x target)]
      rfl

theorem Rigid.map_denote_toBohm {m : Nat} (xs : List (Rigid m)) (target : Fin m → Behavior) :
    (xs.map Rigid.toBohm).map (Bohm.denote target) = xs.map (Rigid.denote target) := by
  rw [List.map_map]
  rfl

mutual

theorem Bohm.denote_secondLayerNormal (width : Nat) (sec : Bohm 0)
    (hs : sec.rootBinders ≤ width + 2) {n m : Nat} (t : Bohm n) (h : t.weight < width)
    (y : Rigid m) (env : Fin n → Option (Rigid m)) (xs : List (Rigid m))
    (target : Fin m → Behavior) :
    (t.secondLayerNormal width sec hs h y env xs).denote target =
      Observation.Behavior.applyList (t.denote (secondLayerEnv width sec y env target))
        (xs.map (Rigid.denote target)) := by
  cases t with
  | bot => simp only [Bohm.secondLayerNormal, Bohm.denote_bot, Observation.Behavior.applyList_bot]
  | top => simp only [Bohm.secondLayerNormal, Bohm.denote_top, Observation.Behavior.applyList_top]
  | join a b =>
    rw [Bohm.secondLayerNormal, Bohm.denote_join,
      Bohm.denote_secondLayerNormal width sec hs a (by change a.weight + b.weight + 1 < width at h; omega)
        y env xs target,
      Bohm.denote_secondLayerNormal width sec hs b (by change a.weight + b.weight + 1 < width at h; omega)
        y env xs target, Bohm.denote_join, Observation.Behavior.applyList_sup]
  | kon b =>
    have hb : b.weight < width := by change b.weight + 1 < width at h; omega
    cases xs with
    | nil =>
      change (Bohm.kon (b.secondLayerNormal width sec hs hb y env [])).denote target = (Bohm.kon b).denote _
      apply Observation.Behavior.ext
      intro x
      rw [Bohm.denote_kon_apply, Bohm.denote_kon_apply]
      exact Bohm.denote_secondLayerNormal width sec hs b hb y env [] target
    | cons x xs =>
      change (b.secondLayerNormal width sec hs hb y env xs).denote target =
        Observation.Behavior.applyList (Observation.Behavior.app ((Bohm.kon b).denote _) (x.denote target)) _
      rw [Bohm.denote_kon_apply]
      exact Bohm.denote_secondLayerNormal width sec hs b hb y env xs target
  | lam b =>
    have hb : b.weight < width := by change b.weight + 1 < width at h; omega
    cases xs with
    | nil =>
      change (Bohm.lam (b.secondLayerNormal width sec hs hb (y.rename Fin.succ) (secondLayerLift env) [])).denote target =
        (Bohm.lam b).denote _
      apply Observation.Behavior.ext
      intro x
      rw [Bohm.denote_lam_apply, Bohm.denote_lam_apply,
        Bohm.denote_secondLayerNormal width sec hs b hb (y.rename Fin.succ) (secondLayerLift env) []
          (Fin.cases x target)]
      simp only [List.map_nil, Observation.Behavior.applyList]
      rw [secondLayerEnv_lift]
    | cons x xs =>
      change (b.secondLayerNormal width sec hs hb y (Fin.cases (some x) env) xs).denote target =
        Observation.Behavior.applyList (Observation.Behavior.app ((Bohm.lam b).denote _) (x.denote target)) _
      rw [Bohm.denote_lam_apply,
        Bohm.denote_secondLayerNormal width sec hs b hb y (Fin.cases (some x) env) xs target,
        secondLayerEnv_cons]
  | head v args =>
    have hc : args.weight < width := by change args.weight + 1 < width at h; omega
    unfold Bohm.secondLayerNormal
    cases hv : env v with
    | some f =>
      change (f.apply (args.secondLayerArgs width sec hs hc y env ++ xs.map Rigid.toBohm)).denote target = _
      rw [Rigid.denote_apply, List.map_append,
        BohmArgs.denote_secondLayerArgs width sec hs args hc y env target,
        Rigid.map_denote_toBohm, Bohm.denote_head_values, Observation.Behavior.applyList_append]
      simp only [secondLayerEnv, hv]
    | none =>
      cases args with
      | nil =>
        cases xs with
        | nil =>
          simp only [Bohm.denote_head_values, BohmArgs.values,
            List.map_nil, Observation.Behavior.applyList, secondLayerEnv, hv]
          exact denote_secondLayerLambdaNormal width sec hs y target
        | cons x xs =>
          have ha : (x.apply (List.replicate width .bot)).denote target =
              Observation.Behavior.applyList (x.denote target) (List.replicate width ⊥) := by
            rw [Rigid.denote_apply]
            simp only [List.map_replicate, Bohm.denote_bot]
          change ((secondLayerResult width sec hs y (x.apply (List.replicate width .bot))).apply
              (xs.map Rigid.toBohm)).denote target = _
          rw [Rigid.denote_apply, Rigid.map_denote_toBohm,
            secondLayerResult_apply width sec hs y _ target _ ha, Bohm.denote_head_values]
          simp only [secondLayerEnv, hv, BohmArgs.values, List.map_cons, Observation.Behavior.applyList]
      | cons b bs =>
        have hb : b.weight < width := by change b.weight + bs.weight + 1 < width at hc; omega
        have ht : bs.weight < width := by change b.weight + bs.weight + 1 < width at hc; omega
        have hroot : b.rootBinders < (List.replicate width (Rigid.bot : Rigid m)).length := by
          simpa only [List.length_replicate] using b.rootBinders_le_weight.trans_lt hb
        let core := b.secondLayerRoot width sec hs hb y env (List.replicate width .bot) hroot
        have ha : core.denote target =
            Observation.Behavior.applyList (b.denote (secondLayerEnv width sec y env target)) (List.replicate width ⊥) := by
          change (b.secondLayerRoot width sec hs hb y env (List.replicate width .bot) hroot).toBohm.denote target = _
          rw [Bohm.toBohm_secondLayerRoot,
            Bohm.denote_secondLayerNormal width sec hs b hb y env (List.replicate width .bot) target]
          simp only [List.map_replicate, Rigid.denote, Rigid.toBohm, Bohm.denote_bot]
        change ((secondLayerResult width sec hs y core).apply
            (bs.secondLayerArgs width sec hs ht y env ++ xs.map Rigid.toBohm)).denote target = _
        rw [Rigid.denote_apply, List.map_append,
          BohmArgs.denote_secondLayerArgs width sec hs bs ht y env target, Rigid.map_denote_toBohm,
          secondLayerResult_apply width sec hs y core target _ ha, Bohm.denote_head_values]
        simp only [secondLayerEnv, hv, BohmArgs.values, Observation.Behavior.applyList_append,
          Observation.Behavior.applyList]

theorem BohmArgs.denote_secondLayerArgs (width : Nat) (sec : Bohm 0)
    (hs : sec.rootBinders ≤ width + 2) {n m : Nat} (args : BohmArgs n) (h : args.weight < width)
    (y : Rigid m) (env : Fin n → Option (Rigid m)) (target : Fin m → Behavior) :
    (args.secondLayerArgs width sec hs h y env).map (Bohm.denote target) =
      args.values (secondLayerEnv width sec y env target) := by
  cases args with
  | nil => rfl
  | cons b bs =>
    have hb : b.weight < width := by change b.weight + bs.weight + 1 < width at h; omega
    have ht : bs.weight < width := by change b.weight + bs.weight + 1 < width at h; omega
    exact congrArg₂ List.cons
      (Bohm.denote_secondLayerNormal width sec hs b hb y env [] target)
      (BohmArgs.denote_secondLayerArgs width sec hs bs ht y env target)

end

/-- Generated ignored binders do not increase the active prefix. This
bound is independent of the size of the returned normal tree. -/
theorem Bohm.rigidDepth_secondLayerNormal (width : Nat) (sec : Bohm 0)
    (hs : sec.rootBinders ≤ width + 2) {n m : Nat} (t : Bohm n) (h : t.weight < width)
    (y : Rigid m) (env : Fin n → Option (Rigid m)) (xs : List (Rigid m)) :
    (t.secondLayerNormal width sec hs h y env xs).rigidDepth ≤ t.rootBinders + 1 := by
  cases t with
  | bot | top => simp only [Bohm.secondLayerNormal, Bohm.rigidDepth, Bohm.rootBinders]; omega
  | join a b =>
    exact max_le
      ((Bohm.rigidDepth_secondLayerNormal width sec hs a
        (by change a.weight + b.weight + 1 < width at h; omega) y env xs).trans
        (Nat.add_le_add_right (Nat.le_max_left _ _) 1))
      ((Bohm.rigidDepth_secondLayerNormal width sec hs b
        (by change a.weight + b.weight + 1 < width at h; omega) y env xs).trans
        (Nat.add_le_add_right (Nat.le_max_right _ _) 1))
  | lam b =>
    have hb : b.weight < width := by change b.weight + 1 < width at h; omega
    cases xs with
    | nil =>
      have hi := Bohm.rigidDepth_secondLayerNormal width sec hs b hb (y.rename Fin.succ) (secondLayerLift env) []
      change (b.secondLayerNormal width sec hs hb (y.rename Fin.succ) (secondLayerLift env) []).rigidDepth + 1 ≤ _
      change _ ≤ b.rootBinders + 1 + 1
      omega
    | cons x xs =>
      have hi := Bohm.rigidDepth_secondLayerNormal width sec hs b hb y (Fin.cases (some x) env) xs
      exact hi.trans (Nat.le_succ _)
  | kon b =>
    have hb : b.weight < width := by change b.weight + 1 < width at h; omega
    cases xs with
    | nil =>
      have hi := Bohm.rigidDepth_secondLayerNormal width sec hs b hb y env []
      change (if (b.secondLayerNormal width sec hs hb y env []).rigidDepth = 0 then 0
        else (b.secondLayerNormal width sec hs hb y env []).rigidDepth + 1) ≤ b.rootBinders + 1 + 1
      split <;> omega
    | cons x xs =>
      have hi := Bohm.rigidDepth_secondLayerNormal width sec hs b hb y env xs
      exact hi.trans (Nat.le_succ _)
  | head v args =>
    change _ ≤ 0 + 1
    unfold Bohm.secondLayerNormal
    cases hv : env v with
    | some f => rw [Rigid.rigidDepth_toBohm]; omega
    | none =>
      cases args with
      | cons b bs => rw [Rigid.rigidDepth_toBohm]; omega
      | nil =>
        cases xs with
        | nil => rw [rigidDepth_secondLayerLambdaNormal]
        | cons x xs => rw [Rigid.rigidDepth_toBohm]; omega

def Bohm.openInput (r : Bohm 0) : Bohm 1 := (r.rename Fin.elim0).appVar 0

theorem Bohm.denote_openInput (r : Bohm 0) (env : Fin 1 → Behavior) :
    r.openInput.denote env = Observation.Behavior.app (r.denote Fin.elim0) (env 0) := by
  rw [Bohm.openInput, Bohm.denote_appVar, Bohm.denote_rename]
  have he : (fun i : Fin 0 => env (Fin.elim0 i)) = Fin.elim0 := funext (fun i => Fin.elim0 i)
  rw [he]

def secondLayerInterposedNormal (width : Nat) (r sec : Bohm 0)
    (hs : sec.rootBinders ≤ width + 2) (hr : r.openInput.weight < width) : Bohm 1 :=
  r.openInput.secondLayerNormal width sec hs hr (.head 0 []) (fun _ => none) []

theorem denote_secondLayerInterposedNormal (width : Nat) (r sec : Bohm 0)
    (hs : sec.rootBinders ≤ width + 2) (hr : r.openInput.weight < width) (target : Fin 1 → Behavior) :
    (secondLayerInterposedNormal width r sec hs hr).denote target =
      Observation.Behavior.app (r.denote Fin.elim0)
        (Observation.Behavior.app (EtaProjection.oneLayerMask width).denote
          (Observation.Behavior.app (sec.denote Fin.elim0) (target 0))) := by
  rw [secondLayerInterposedNormal,
    Bohm.denote_secondLayerNormal width sec hs r.openInput hr (.head 0 []) (fun _ => none) [] target]
  simp only [List.map_nil, Observation.Behavior.applyList]
  rw [Bohm.denote_openInput]
  change Observation.Behavior.app (r.denote Fin.elim0) ((secondLayerValue width sec (.head 0 [])).denote target) = _
  rw [denote_secondLayerValue, Rigid.denote_head]
  rfl

def EtaProjection.twoLayerMask (width : Nat) : EtaProjection :=
  .arrow (oneLayerMask width) (oneLayerMask width)

/-- Width controls the original retraction subtrees as well as the
section's root binders. The returned tree normalizes the whole composite. -/
def secondLayerCompositeNormal (width : Nat) (r sec : Bohm 0)
    (hs : sec.rootBinders ≤ width + 2) (hr : r.openInput.weight < width) : Bohm 0 :=
  .lam ((EtaProjection.oneLayerMask width).normalizer.cut
    ((EtaProjection.oneLayerMask width).normalizer.maskVar 0
      (secondLayerInterposedNormal width r sec hs hr)))

theorem denote_secondLayerCompositeNormal (width : Nat) (r sec : Bohm 0)
    (hs : sec.rootBinders ≤ width + 2) (hr : r.openInput.weight < width) :
    (secondLayerCompositeNormal width r sec hs hr).denote Fin.elim0 =
      Algebra.comp
        (Observation.Behavior.app (EtaProjection.twoLayerMask width).denote (r.denote Fin.elim0))
        (Observation.Behavior.app (EtaProjection.twoLayerMask width).denote (sec.denote Fin.elim0)) := by
  apply Observation.Behavior.ext
  intro x
  rw [secondLayerCompositeNormal, Bohm.denote_lam_apply,
    (EtaProjection.oneLayerMask width).normalizer.cut_correct,
    ProjectionNormalizer.maskVar_correct, denote_secondLayerInterposedNormal]
  simp only [Function.update_self, Fin.cases_zero]
  rw [Observation.Behavior.comp_apply, EtaProjection.twoLayerMask, EtaProjection.denote,
    Observation.Behavior.projectionArrow_apply, Observation.Behavior.projectionArrow_apply]
  have hi (z : Behavior) :
      Observation.Behavior.app (EtaProjection.oneLayerMask width).denote
        (Observation.Behavior.app (EtaProjection.oneLayerMask width).denote z) =
      Observation.Behavior.app (EtaProjection.oneLayerMask width).denote z := by
    simpa only [Observation.Behavior.comp_apply] using
      congrArg (fun f : Behavior => Observation.Behavior.app f z)
        (Observation.Behavior.EtaProjection_idempotent (EtaProjection.oneLayerMask width))
  rw [hi]

theorem EtaProjection.twoLayerMask_rank (width : Nat) :
    Observation.Behavior.MaskRank 2 (twoLayerMask width).denote :=
  .arrow (oneLayerMask_rank width) (oneLayerMask_rank width)

def secondLayerAdmissible (width : Nat) (r sec : Bohm 0)
    (hs : sec.rootBinders ≤ width + 2) (hr : r.openInput.weight < width) : Bool :=
  let result := secondLayerCompositeNormal width r sec hs hr
  identityCompare result.weight result

theorem secondLayerAdmissible_iff (width : Nat) (r sec : Bohm 0)
    (hs : sec.rootBinders ≤ width + 2) (hr : r.openInput.weight < width) :
    secondLayerAdmissible width r sec hs hr = true ↔
      Algebra.Admissible
        (Observation.Behavior.app (EtaProjection.twoLayerMask width).denote (r.denote Fin.elim0))
        (Observation.Behavior.app (EtaProjection.twoLayerMask width).denote (sec.denote Fin.elim0)) := by
  rw [secondLayerAdmissible, Observation.Behavior.identityCompare_iff _ _ le_rfl,
    denote_secondLayerCompositeNormal]
  rfl

theorem secondLayerAdmissible_of_admissible (width : Nat) (r sec : Bohm 0)
    (hs : sec.rootBinders ≤ width + 2) (hr : r.openInput.weight < width)
    (ha : Algebra.Admissible (r.denote Fin.elim0) (sec.denote Fin.elim0)) :
    secondLayerAdmissible width r sec hs hr = true := by
  apply (secondLayerAdmissible_iff width r sec hs hr).mpr
  apply Algebra.admissible_mono ha
  · simpa only [Observation.Behavior.identity_apply] using
      Observation.Behavior.app_mono (Observation.Behavior.EtaProjection_le_identity
        (EtaProjection.twoLayerMask width)) (le_rfl : r.denote Fin.elim0 ≤ _)
  · simpa only [Observation.Behavior.identity_apply] using
      Observation.Behavior.app_mono (Observation.Behavior.EtaProjection_le_identity
        (EtaProjection.twoLayerMask width)) (le_rfl : sec.denote Fin.elim0 ≤ _)

end Hstar
