module

public import Hstar.Oracle.NormalForm
public import Hstar.Testable
import Hstar.Semi
import Hstar.TuringFixedPoint

/-! # Finite simultaneous Bohm separation and infinite-normal-form obstruction

Constructs pure SKJ combinators separating any closed pure beta-normal form from
any finite set of distinct closed pure beta-normal forms (`I` vs `BOT`), builds
flat equality tests and enumerators on any finite list of normal forms, and
proves by Scott continuity on `Y CB = I` that no definable `(cast, test)` pair
or equality test can cover all infinitely many closed pure beta-normal forms.
-/

@[expose] public noncomputable section

namespace Hstar.Oracle.BohmSeparation

open Observation (Behavior)
open Observation.Behavior TypeConstruction TestingLogic
open Hstar.Oracle.PureNormal

local notation "TOP" => (Top.top : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)
local notation "B" => (Algebra.denote Term.b : Behavior)
local notation "C" => (Algebra.denote Term.c : Behavior)
local notation "S" => (Algebra.denote Term.s : Behavior)
local notation "ap" => Behavior.app

private theorem id_ne_bot : I ≠ (⊥ : Behavior) := by
  intro h
  have h1 := congrArg (fun f => ap f TOP) h
  rw [Behavior.identity_apply, Behavior.bot_apply] at h1
  exact _root_.top_ne_bot h1

private theorem b_app (f g x : Behavior) : ap (ap (ap B f) g) x = ap f (ap g x) :=
  Algebra.b_apply (D := Behavior) f g x

private theorem c_app (f x y : Behavior) : ap (ap (ap C f) x) y = ap (ap f y) x :=
  Algebra.c_apply (D := Behavior) f x y

private theorem s_app (f g x : Behavior) : ap (ap (ap S f) g) x = ap (ap f x) (ap g x) :=
  Algebra.s_apply (D := Behavior) f g x

private theorem app_fixed_le_of_unfold (g f z : Behavior)
    (h : ∀ n, ap g (unfold f n) ≤ z) : ap g (fixed f) ≤ z := by
  induction g using Quotient.inductionOn with | h c
  exact (fixed_context_le_iff_unfold f z (.appRight c .hole)).mpr h

private theorem list_split_at {α : Type} (l : List α) {i : Nat} (hi : i < l.length) :
    l = l.take i ++ l[i] :: l.drop (i + 1) := by
  have h1 := List.take_append_getElem (l := l) (i := i) hi
  have h2 := List.take_append_drop (i + 1) l
  rw [← h1] at h2
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h2.symm

/-! ## Elementary combinator builders -/

/-- `ap (applyListComb args) x = applyList x args`. -/
def applyListComb : List Behavior → Behavior
  | [] => I
  | a :: as => Algebra.comp (applyListComb as) (ap (Algebra.denote .box) a)

theorem applyListComb_apply (args : List Behavior) (x : Behavior) :
    ap (applyListComb args) x = applyList x args := by
  induction args generalizing x with
  | nil => exact Behavior.identity_apply x
  | cons a as ih =>
    rw [applyListComb, Behavior.comp_apply, ih]
    change applyList (ap (Behavior.box a) x) as = applyList (ap x a) as
    rw [Behavior.box_apply]

/-- `kFn m` ignores `m` arguments after its first argument:
`applyList (ap (kFn m) c) ys = c` when `ys.length = m`. -/
def kFn : Nat → Behavior
  | 0 => I
  | m + 1 => Algebra.comp K (kFn m)

theorem kFn_applyList : ∀ (m : Nat) (c : Behavior) (ys : List Behavior),
    ys.length = m → applyList (ap (kFn m) c) ys = c
  | 0, c, [], _ => Behavior.identity_apply c
  | m + 1, c, y :: ys, hlen => by
    change applyList (ap (ap (Algebra.comp K (kFn m)) c) y) ys = c
    rw [Behavior.comp_apply, Behavior.k_apply]
    exact kFn_applyList m c ys (Nat.succ.inj hlen)

/-- `constK m c` ignores `m` arguments and returns `c`. -/
def constK (m : Nat) (c : Behavior) : Behavior := ap (kFn m) c

theorem constK_applyList (m : Nat) (c : Behavior) (xs : List Behavior) (h : xs.length = m) :
    applyList (constK m c) xs = c :=
  kFn_applyList m c xs h

/-- `projApply pre post f` ignores `pre` arguments, applies `f` to the next argument,
and ignores `post` trailing arguments. -/
def projApply : Nat → Nat → Behavior → Behavior
  | 0, post, f => Algebra.comp (kFn post) f
  | pre + 1, post, f => ap K (projApply pre post f)

theorem projApply_applyList :
    ∀ (pre post : Nat) (f : Behavior) (xs ys : List Behavior) (x : Behavior),
      xs.length = pre → ys.length = post →
      applyList (projApply pre post f) (xs ++ x :: ys) = ap f x
  | 0, post, f, [], ys, x, _, hys => by
    change applyList (ap (Algebra.comp (kFn post) f) x) ys = ap f x
    rw [Behavior.comp_apply]
    exact kFn_applyList post (ap f x) ys hys
  | pre + 1, post, f, a :: xs, ys, x, hxs, hys => by
    change applyList (ap (ap K (projApply pre post f)) a) (xs ++ x :: ys) = ap f x
    rw [Behavior.k_apply]
    exact projApply_applyList pre post f xs ys x (Nat.succ.inj hxs) hys

/-- `(k + 1)`-ary S-combinator for pointwise application of two `k`-argument functions. -/
def sStep : Nat → Behavior
  | 0 => S
  | k + 1 => Algebra.comp S (ap B (sStep k))

private theorem sStep_applyList : ∀ (k : Nat) (f g : Behavior) (xs : List Behavior),
    xs.length = k + 1 →
    applyList (ap (ap (sStep k) f) g) xs = ap (applyList f xs) (applyList g xs)
  | 0, f, g, [x], _ => s_app f g x
  | k + 1, f, g, x :: xs, hlen => by
    change applyList (ap (ap (ap (Algebra.comp S (ap B (sStep k))) f) g) x) xs = _
    rw [Behavior.comp_apply, s_app]
    have hb : ap (ap (ap B (sStep k)) f) x = ap (sStep k) (ap f x) :=
      Algebra.b_apply (D := Behavior) (sStep k) f x
    rw [hb, sStep_applyList k (ap f x) (ap g x) xs (Nat.succ.inj hlen)]
    rfl

/-- Pointwise application of two `m`-argument combinators. -/
def sIter : Nat → Behavior → Behavior → Behavior
  | 0, f, g => ap f g
  | k + 1, f, g => ap (ap (sStep k) f) g

theorem sIter_applyList : ∀ (m : Nat) (f g : Behavior) (xs : List Behavior),
    xs.length = m → applyList (sIter m f g) xs = ap (applyList f xs) (applyList g xs)
  | 0, _, _, [], _ => rfl
  | k + 1, f, g, xs, hlen => sStep_applyList k f g xs hlen

/-- Conjoin a list of `m`-argument `{I, ⊥}`-valued combinators. -/
def conjApply (m : Nat) : List Behavior → Behavior
  | [] => constK m I
  | h :: hs => sIter m h (conjApply m hs)

theorem conjApply_eq_id (m : Nat) (hs : List Behavior) (xs : List Behavior)
    (hlen : xs.length = m) (hall : ∀ h ∈ hs, applyList h xs = I) :
    applyList (conjApply m hs) xs = I := by
  induction hs with
  | nil => exact constK_applyList m I xs hlen
  | cons h hs ih =>
    rw [conjApply, sIter_applyList m h _ xs hlen,
      hall h (List.mem_cons_self ..), Behavior.identity_apply]
    exact ih fun h' hh' => hall h' (List.mem_cons_of_mem h hh')

theorem conjApply_eq_bot (m : Nat) (hs : List Behavior) (xs : List Behavior)
    (hlen : xs.length = m)
    (hvals : ∀ h ∈ hs, applyList h xs = I ∨ applyList h xs = ⊥)
    (hex : ∃ h ∈ hs, applyList h xs = ⊥) :
    applyList (conjApply m hs) xs = ⊥ := by
  induction hs with
  | nil => rcases hex with ⟨_, hmem, _⟩; cases hmem
  | cons h hs ih =>
    rw [conjApply, sIter_applyList m h _ xs hlen]
    rcases hvals h (List.mem_cons_self ..) with hh | hh
    · rw [hh, Behavior.identity_apply]
      rcases hex with ⟨h0, hmem, hbot⟩
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact (id_ne_bot (hh.symm.trans hbot)).elim
      · exact ih (fun h' hh' => hvals h' (List.mem_cons_of_mem h hh')) ⟨h0, hmem', hbot⟩
    · rw [hh, Behavior.bot_apply]

/-! ## Finite simultaneous Bohm separation -/

private def argsToList {n : Nat} : PureNormalArgs n → List (PureNormal n)
  | .nil => []
  | .cons x xs => x :: argsToList xs

private theorem argsToList_length {n : Nat} :
    ∀ xs : PureNormalArgs n, (argsToList xs).length = lengthArgs xs
  | .nil => rfl
  | .cons _ xs => congrArg Nat.succ (argsToList_length xs)

private theorem denoteArgs_eq_map {n : Nat} (env : Fin n → Behavior) :
    ∀ xs : PureNormalArgs n, denoteArgs env xs = (argsToList xs).map (fun u => u.denote env)
  | .nil => rfl
  | .cons x xs => congrArg (List.cons (x.denote env)) (denoteArgs_eq_map env xs)

private theorem depth_mem_argsToList {n : Nat} :
    ∀ (xs : PureNormalArgs n) (u : PureNormal n), u ∈ argsToList xs → u.depth ≤ depthArgs xs
  | .nil, _, hu => by cases hu
  | .cons x xs, u, hu => by
    rcases List.mem_cons.mp hu with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (depth_mem_argsToList xs u hmem) (le_max_right _ _)

private theorem maxArity_mem_argsToList {n : Nat} :
    ∀ (xs : PureNormalArgs n) (u : PureNormal n),
      u ∈ argsToList xs → u.maxArity ≤ maxArityArgs xs
  | .nil, _, hu => by cases hu
  | .cons x xs, u, hu => by
    rcases List.mem_cons.mp hu with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (maxArity_mem_argsToList xs u hmem) (le_max_right _ _)

private theorem tupleProbe_dispatch {w M k : Nat} {xs stack : List Behavior}
    (hx : xs.length ≤ w) (hk : k = w - xs.length) (hkl : k < M) (hsl : stack.length = M) :
    applyList (applyList (Observation.tupleProbe w) xs) stack =
      applyList (stack[k]'(by omega)) (xs ++ stack.take k ++ stack.drop (k + 1)) := by
  have hlen : (xs ++ stack.take k).length = w := by
    rw [List.length_append, List.length_take_of_le (by omega)]; omega
  have hst : stack = (stack.take k ++ [stack[k]'(by omega)]) ++ stack.drop (k + 1) := by
    rw [List.take_append_getElem (by omega), List.take_append_drop]
  conv_lhs => rw [hst, ← applyList_append, ← List.append_assoc, applyList_append,
    ← List.append_assoc, Observation.tupleProbe_apply _ hlen]
  rw [← applyList_append]

private theorem distinct_slot_of_ne {A k : Nat} {v1 v2 : Fin k} {l1 l2 : Nat}
    (hl1 : l1 ≤ A) (hl2 : l2 ≤ A) (hne : v1 ≠ v2 ∨ l1 ≠ l2) :
    (v1.rev.val + 1) * (A + 1) - l1 ≠ (v2.rev.val + 1) * (A + 1) - l2 := by
  intro heq
  have hv : v1 = v2 := by
    have hrev : v1.rev.val = v2.rev.val := by
      by_contra hne_r
      rcases lt_or_gt_of_ne hne_r with hlt | hgt
      · have hstep : (v1.rev.val + 1) * (A + 1) + (A + 1) ≤ (v2.rev.val + 1) * (A + 1) := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right (A + 1) (Nat.succ_le_of_lt (Nat.succ_lt_succ hlt))
        omega
      · have hstep : (v2.rev.val + 1) * (A + 1) + (A + 1) ≤ (v1.rev.val + 1) * (A + 1) := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right (A + 1) (Nat.succ_le_of_lt (Nat.succ_lt_succ hgt))
        omega
    have : v1.rev = v2.rev := Fin.ext hrev
    simpa using congrArg Fin.rev this
  subst hv
  rcases hne with hne | hne
  · exact hne rfl
  · have h1 : l1 ≤ (v1.rev.val + 1) * (A + 1) :=
      le_trans (Nat.le_succ_of_le hl1) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have h2 : l2 ≤ (v1.rev.val + 1) * (A + 1) :=
      le_trans (Nat.le_succ_of_le hl2) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    omega

/-- Simultaneous separation in `levelEnv A n` by structural induction on depth bound `D`. -/
private theorem bohm_sep_aux (D A : Nat) :
    ∀ {n : Nat} (t : PureNormal n) (others : List (PureNormal n)),
      t.depth ≤ D → t.maxArity + D ≤ A →
      (∀ u ∈ others, u.depth ≤ D ∧ u.maxArity + D ≤ A ∧
        u.denote (levelEnv A n) ≠ t.denote (levelEnv A n)) →
      ∃ sep : Behavior,
        ap sep (t.denote (levelEnv A n)) = I ∧
        (∀ u ∈ others, ap sep (u.denote (levelEnv A n)) = ⊥) ∧
        ap sep ⊥ = ⊥ ∧
        ap sep TOP = TOP := by
  classical
  induction D with
  | zero =>
    intro n t _ ht _ _
    cases t <;> simp [depth] at ht
  | succ D ih =>
    intro n t others ht hmt hothers
    let k : Nat := others.foldl (fun acc u => max acc u.lamCount) t.lamCount
    have hk_t : t.lamCount ≤ k := by
      have hge : ∀ (l : List (PureNormal n)) (a : Nat), a ≤ l.foldl (fun acc u => max acc u.lamCount) a := by
        intro l; induction l with
        | nil => intro a; exact le_rfl
        | cons x xs ihx => intro a; exact le_trans (le_max_left _ _) (ihx _)
      exact hge others t.lamCount
    have hk_u : ∀ u ∈ others, u.lamCount ≤ k := by
      have hmem : ∀ (l : List (PureNormal n)) (a : Nat) (u : PureNormal n),
          u ∈ l → u.lamCount ≤ l.foldl (fun acc v => max acc v.lamCount) a := by
        intro l; induction l with
        | nil => intro _ _ hu; cases hu
        | cons x xs ihx =>
          intro a u hu
          rcases List.mem_cons.mp hu with rfl | hmem'
          · have hge : ∀ (l' : List (PureNormal n)) (b : Nat),
                b ≤ l'.foldl (fun acc v => max acc v.lamCount) b := by
              intro l'; induction l' with
              | nil => intro b; exact le_rfl
              | cons y ys ihy => intro b; exact le_trans (le_max_left _ _) (ihy _)
            exact le_trans (le_max_right _ _) (hge xs _)
          · exact ihx _ u hmem'
      exact hmem others t.lamCount
    have hk_le : k ≤ D := by
      have hbound : ∀ (l : List (PureNormal n)) (a : Nat),
          a ≤ D → (∀ u ∈ l, u.lamCount ≤ D) →
          l.foldl (fun acc u => max acc u.lamCount) a ≤ D := by
        intro l; induction l with
        | nil => intro a ha _; exact ha
        | cons x xs ihx =>
          intro a ha hl
          exact ihx _ (max_le ha (hl x (List.mem_cons_self ..)))
            fun u hu => hl u (List.mem_cons_of_mem x hu)
      have htd := lamCount_le_depth t
      exact hbound others t.lamCount (by omega) fun u hu => by
        have hud := lamCount_le_depth u
        have huD := (hothers u hu).1
        omega
    obtain ⟨vt, xst, hpt, hlent, hmat, hdt⟩ := peelEta_isHead k t hk_t
    let wt := (vt.rev.val + 1) * (A + 1)
    let kt := wt - lengthArgs xst
    let M := (n + k + 1) * (A + 1) + 1
    have hkt_lt : kt < M := by
      have h1 : vt.rev.val + 1 ≤ n + k := vt.rev.isLt
      have h2 : wt ≤ (n + k) * (A + 1) := Nat.mul_le_mul_right (A + 1) h1
      have h3 : (n + k) * (A + 1) ≤ (n + k + 1) * (A + 1) :=
        Nat.mul_le_mul_right (A + 1) (Nat.le_succ _)
      omega
    have hlt_w : lengthArgs xst ≤ wt := by
      have h1 : lengthArgs xst ≤ A := by omega
      exact le_trans (Nat.le_succ_of_le h1) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    let total := wt + (M - 1 - kt)
    have htotal_ge : lengthArgs xst ≤ total := le_trans hlt_w (Nat.le_add_right _ _)
    -- Build per-argument separators for all `j < lengthArgs xst`.
    let lt := argsToList xst
    have hlt_len : lt.length = lengthArgs xst := argsToList_length xst
    -- For each `u ∈ others` that peels to the same head `vt` and same spine length,
    -- collect its peeled argument list.
    have hpeel_u : ∀ u ∈ others,
        ∃ vu xsu, peelEta k u = .head vu xsu ∧
          lengthArgs xsu ≤ u.maxArity + k ∧
          maxArityArgs xsu ≤ u.maxArity ∧
          depthArgs xsu + 1 ≤ max u.depth 2 :=
      fun u hu => peelEta_isHead k u (hk_u u hu)
    -- Construct the handler for `stack[kt]`.
    have hhandler : ∃ handler : Behavior,
        (∀ rest : List Behavior, rest.length = total - lengthArgs xst →
          applyList handler (denoteArgs (levelEnv A (n + k)) xst ++ rest) = I) ∧
        (∀ u ∈ others, ∀ xsu : PureNormalArgs (n + k),
          peelEta k u = .head vt xsu → lengthArgs xsu = lengthArgs xst →
          ∀ rest : List Behavior, rest.length = total - lengthArgs xst →
            applyList handler (denoteArgs (levelEnv A (n + k)) xsu ++ rest) = ⊥) := by
      cases D with
      | zero =>
        -- When `D = 0`, `t` has depth 1, so `xst = .nil` and no `u ∈ others` can have the
        -- same head `vt` and length 0 (they would have equal denotation!).
        have hxst_nil : lengthArgs xst = 0 := by
          have hmt0 : t.maxArity = 0 := by
            cases t with
            | lam b => cases b <;> simp [depth] at ht
            | head _ ys =>
              cases ys with
              | nil => rfl
              | cons y _ =>
                have : 1 ≤ y.depth := by cases y <;> simp [depth]
                simp [depth, depthArgs] at ht; omega
          omega
        refine ⟨constK total I, ?_, ?_⟩
        · intro rest hrest
          apply constK_applyList
          rw [List.length_append, denoteArgs_length, hxst_nil]; omega
        · intro u hu xsu hpu hlu _ _
          exfalso
          have hnil1 : xst = .nil := by
            cases xst with | nil => rfl | cons _ _ => simp [lengthArgs] at hxst_nil
          have hnil2 : xsu = .nil := by
            cases xsu with | nil => rfl | cons _ _ => simp [lengthArgs] at hlu; omega
          have hpeel_all : ∀ env : Fin (n + k) → Behavior,
              (peelEta k u).denote env = (peelEta k t).denote env := fun env => by
            rw [hpu, hpt, hnil1, hnil2]
          exact (hothers u hu).2.2 (denote_eq_of_peelEta_eq k u t hpeel_all (levelEnv A n))
      | succ D' =>
        -- For each `j : Fin (lengthArgs xst)`, separate `lt[j]` from all differing `u`-args at `j`.
        have hsep_j : ∀ j : Fin (lengthArgs xst),
            ∃ sepj : Behavior,
              ap sepj ((lt[j.val]'(by omega)).denote (levelEnv A (n + k))) = I ∧
              ∀ (u : PureNormal n) (hu : u ∈ others) (xsu : PureNormalArgs (n + k)),
                peelEta k u = .head vt xsu → (hlu : lengthArgs xsu = lengthArgs xst) →
                ((argsToList xsu)[j.val]'(by rw [argsToList_length]; omega)).denote (levelEnv A (n + k)) ≠
                  (lt[j.val]'(by omega)).denote (levelEnv A (n + k)) →
                ap sepj (((argsToList xsu)[j.val]'(by rw [argsToList_length]; omega)).denote
                  (levelEnv A (n + k))) = ⊥ := by
          intro j
          let tj := lt[j.val]'(by omega)
          -- Collect all differing `j`-th arguments from `others`.
          let othersj : List (PureNormal (n + k)) :=
            others.filterMap fun u =>
              if hu : u ∈ others then
                match peelEta k u with
                | .head vu xsu =>
                  if hv : vu = vt ∧ lengthArgs xsu = lengthArgs xst then
                    let uj := (argsToList xsu)[j.val]'(by rw [argsToList_length]; omega)
                    if uj.denote (levelEnv A (n + k)) ≠ tj.denote (levelEnv A (n + k)) then
                      some uj
                    else none
                  else none
                | .lam _ => none
              else none
          have htj_d : tj.depth ≤ D' + 1 := by
            have := depth_mem_argsToList xst tj (List.getElem_mem ..)
            omega
          have htj_m : tj.maxArity + (D' + 1) ≤ A := by
            have := maxArity_mem_argsToList xst tj (List.getElem_mem ..)
            omega
          have hothersj : ∀ w ∈ othersj, w.depth ≤ D' + 1 ∧ w.maxArity + (D' + 1) ≤ A ∧
              w.denote (levelEnv A (n + k)) ≠ tj.denote (levelEnv A (n + k)) := by
            intro w hw
            simp only [othersj, List.mem_filterMap] at hw
            rcases hw with ⟨u, hu, hsome⟩
            rw [dite_eq_left hu] at hsome
            obtain ⟨vu, xsu, hpu, _, hmau, hdu⟩ := hpeel_u u hu
            rw [hpu] at hsome
            dsimp only at hsome
            by_cases hv : vu = vt ∧ lengthArgs xsu = lengthArgs xst
            · rw [dite_eq_left hv] at hsome
              by_cases hne : ((argsToList xsu)[j.val]'(by rw [argsToList_length]; omega)).denote
                  (levelEnv A (n + k)) ≠ tj.denote (levelEnv A (n + k))
              · rw [ite_eq_left hne] at hsome
                injection hsome with hweq
                subst hweq
                have hu_b := hothers u hu
                let uj := (argsToList xsu)[j.val]'(by rw [argsToList_length]; omega)
                have hwd := depth_mem_argsToList xsu uj (List.getElem_mem ..)
                have hwm := maxArity_mem_argsToList xsu uj (List.getElem_mem ..)
                dsimp only [uj] at hwd hwm
                have hmax2 : max u.depth 2 ≤ D' + 2 := max_le hu_b.1 (by omega)
                exact ⟨by omega, by omega, hne⟩
              · rw [ite_eq_right hne] at hsome; cases hsome
            · rw [dite_eq_right hv] at hsome; cases hsome
          obtain ⟨sepj, hsepj_t, hsepj_o, _, _⟩ := ih tj othersj htj_d htj_m hothersj
          refine ⟨sepj, hsepj_t, fun u hu xsu hpu hlu hne => ?_⟩
          apply hsepj_o
          simp only [othersj, List.mem_filterMap]
          refine ⟨u, hu, ?_⟩
          rw [dite_eq_left hu, hpu]
          dsimp only
          rw [dite_eq_left (⟨rfl, hlu⟩ : vt = vt ∧ lengthArgs xsu = lengthArgs xst), ite_eq_left hne]
        choose sepj hsepj_t hsepj_o using hsep_j
        let hs : List Behavior := List.ofFn fun j : Fin (lengthArgs xst) =>
          projApply j.val (total - 1 - j.val) (sepj j)
        refine ⟨conjApply total hs, ?_, ?_⟩
        · intro rest hrest
          have hlen_all : (denoteArgs (levelEnv A (n + k)) xst ++ rest).length = total := by
            rw [List.length_append, denoteArgs_length]; omega
          apply conjApply_eq_id total hs _ hlen_all
          intro h hh
          simp only [hs, List.mem_ofFn] at hh
          rcases hh with ⟨j, rfl⟩
          let all := denoteArgs (levelEnv A (n + k)) xst ++ rest
          have hj_lt : j.val < all.length := by rw [hlen_all]; omega
          have hget : all[j.val] = (lt[j.val]'(by omega)).denote (levelEnv A (n + k)) := by
            have h1 : j.val < (denoteArgs (levelEnv A (n + k)) xst).length := by
              rw [denoteArgs_length]; exact j.isLt
            dsimp only [all]
            rw [List.getElem_append_left h1]
            simp only [denoteArgs_eq_map, List.getElem_map, lt]
          change applyList (projApply j.val (total - 1 - j.val) (sepj j)) all = I
          rw [list_split_at all hj_lt, projApply_applyList j.val (total - 1 - j.val) (sepj j)
            (all.take j.val) (all.drop (j.val + 1)) all[j.val]
            (by rw [List.length_take, hlen_all]; omega)
            (by rw [List.length_drop, hlen_all]; omega), hget]
          exact hsepj_t j
        · intro u hu xsu hpu hlu rest hrest
          have hlen_all : (denoteArgs (levelEnv A (n + k)) xsu ++ rest).length = total := by
            rw [List.length_append, denoteArgs_length]; omega
          have hargs_ne : ∃ j : Fin (lengthArgs xst),
              ((argsToList xsu)[j.val]'(by rw [argsToList_length]; omega)).denote (levelEnv A (n + k)) ≠
                (lt[j.val]'(by omega)).denote (levelEnv A (n + k)) := by
            by_contra hall_eq
            push Not at hall_eq
            obtain ⟨vu', xsu', hpu', _, hmau, hdu⟩ := hpeel_u u hu
            rw [hpu] at hpu'
            injection hpu' with _ _ hxsu_eq
            rw [← hxsu_eq] at hmau hdu
            have hu_b := hothers u hu
            have hpeel_all : ∀ env : Fin (n + k) → Behavior,
                (peelEta k u).denote env = (peelEta k t).denote env := by
              intro env
              rw [hpu, hpt, denote_head, denote_head]
              congr 1
              rw [denoteArgs_eq_map, denoteArgs_eq_map]
              apply List.ext_getElem
              · simp [argsToList_length, hlu]
              · intro i hi1 hi2
                rw [List.getElem_map, List.getElem_map]
                have hi' : i < lengthArgs xst := by
                  simp only [List.length_map, argsToList_length] at hi2; exact hi2
                let ui := (argsToList xsu)[i]'(by rw [argsToList_length]; omega)
                let ti := (argsToList xst)[i]'(by rw [argsToList_length]; omega)
                have hui_d : ui.depth ≤ D' + 1 := by
                  have h1 := depth_mem_argsToList xsu ui (List.getElem_mem ..)
                  have h2 : max u.depth 2 ≤ D' + 2 := max_le hu_b.1 (by omega)
                  omega
                have hti_d : ti.depth ≤ D' + 1 := by
                  have h1 := depth_mem_argsToList xst ti (List.getElem_mem ..)
                  have h2 : max t.depth 2 ≤ D' + 2 := max_le ht (by omega)
                  omega
                have hui_m : ui.maxArity + (D' + 1) ≤ A := by
                  have := maxArity_mem_argsToList xsu ui (List.getElem_mem ..); omega
                have hti_m : ti.maxArity + (D' + 1) ≤ A := by
                  have := maxArity_mem_argsToList xst ti (List.getElem_mem ..); omega
                exact bohm_antichain_aux (D' + 1) A ui ti hui_d hti_d hui_m hti_m
                  (hall_eq ⟨i, hi'⟩).le env
            exact (hothers u hu).2.2 (denote_eq_of_peelEta_eq k u t hpeel_all (levelEnv A n))
          apply conjApply_eq_bot total hs _ hlen_all
          · intro h hh
            simp only [hs, List.mem_ofFn] at hh
            rcases hh with ⟨j, rfl⟩
            let all := denoteArgs (levelEnv A (n + k)) xsu ++ rest
            have hj_lt : j.val < all.length := by rw [hlen_all]; omega
            have hget : all[j.val] =
                ((argsToList xsu)[j.val]'(by rw [argsToList_length]; omega)).denote
                  (levelEnv A (n + k)) := by
              have h1 : j.val < (denoteArgs (levelEnv A (n + k)) xsu).length := by
                rw [denoteArgs_length]; omega
              dsimp only [all]
              rw [List.getElem_append_left h1]
              simp only [denoteArgs_eq_map, List.getElem_map]
            change applyList (projApply j.val (total - 1 - j.val) (sepj j)) all = I ∨
              applyList (projApply j.val (total - 1 - j.val) (sepj j)) all = ⊥
            rw [list_split_at all hj_lt, projApply_applyList j.val (total - 1 - j.val) (sepj j)
              (all.take j.val) (all.drop (j.val + 1)) all[j.val]
              (by rw [List.length_take, hlen_all]; omega)
              (by rw [List.length_drop, hlen_all]; omega), hget]
            by_cases hjeq : ((argsToList xsu)[j.val]'(by rw [argsToList_length]; omega)).denote
                (levelEnv A (n + k)) = (lt[j.val]'(by omega)).denote (levelEnv A (n + k))
            · rw [hjeq]; exact Or.inl (hsepj_t j)
            · exact Or.inr (hsepj_o j u hu xsu hpu hlu hjeq)
          · rcases hargs_ne with ⟨j, hne⟩
            refine ⟨projApply j.val (total - 1 - j.val) (sepj j),
              by simp only [hs, List.mem_ofFn]; exact ⟨j, rfl⟩, ?_⟩
            let all := denoteArgs (levelEnv A (n + k)) xsu ++ rest
            have hj_lt : j.val < all.length := by rw [hlen_all]; omega
            have hget : all[j.val] =
                ((argsToList xsu)[j.val]'(by rw [argsToList_length]; omega)).denote
                  (levelEnv A (n + k)) := by
              have h1 : j.val < (denoteArgs (levelEnv A (n + k)) xsu).length := by
                rw [denoteArgs_length]; omega
              dsimp only [all]
              rw [List.getElem_append_left h1]
              simp only [denoteArgs_eq_map, List.getElem_map]
            change applyList (projApply j.val (total - 1 - j.val) (sepj j)) all = ⊥
            rw [list_split_at all hj_lt, projApply_applyList j.val (total - 1 - j.val) (sepj j)
              (all.take j.val) (all.drop (j.val + 1)) all[j.val]
              (by rw [List.length_take, hlen_all]; omega)
              (by rw [List.length_drop, hlen_all]; omega), hget]
            exact hsepj_o j u hu xsu hpu hlu hne
    obtain ⟨handler, hhandler_t, hhandler_u⟩ := hhandler
    let stack : List Behavior := List.ofFn fun i : Fin M => if i.val = kt then handler else ⊥
    have hstack_len : stack.length = M := List.length_ofFn
    let sep := applyListComb (freshProbes A n k ++ stack)
    refine ⟨sep, ?_, ?_, ?_, ?_⟩
    · rw [applyListComb_apply, applyList_append, denote_peelEta_levelEnv, hpt, denote_head]
      have hlen_xst : (denoteArgs (levelEnv A (n + k)) xst).length ≤ wt := by
        rw [denoteArgs_length]; exact hlt_w
      simp only [levelEnv]
      rw [tupleProbe_dispatch hlen_xst (by rw [denoteArgs_length]) hkt_lt hstack_len]
      simp only [stack, List.getElem_ofFn, ↓reduceIte, List.append_assoc]
      exact hhandler_t _ (by
        simp only [List.length_append, List.length_take, List.length_drop, List.length_ofFn, total]
        omega)
    · intro u hu
      rw [applyListComb_apply, applyList_append, denote_peelEta_levelEnv]
      obtain ⟨vu, xsu, hpu, hlenu, _, _⟩ := hpeel_u u hu
      rw [hpu, denote_head]
      let wu := (vu.rev.val + 1) * (A + 1)
      let ku := wu - lengthArgs xsu
      have hu_b := hothers u hu
      have hlu_A : lengthArgs xsu ≤ A := by omega
      have hlu_w : lengthArgs xsu ≤ wu :=
        le_trans (Nat.le_succ_of_le hlu_A) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      have hku_lt : ku < M := by
        have h1 : vu.rev.val + 1 ≤ n + k := vu.rev.isLt
        have h2 : wu ≤ (n + k) * (A + 1) := Nat.mul_le_mul_right (A + 1) h1
        have h3 : (n + k) * (A + 1) ≤ (n + k + 1) * (A + 1) :=
          Nat.mul_le_mul_right (A + 1) (Nat.le_succ _)
        omega
      have hlen_xsu : (denoteArgs (levelEnv A (n + k)) xsu).length ≤ wu := by
        rw [denoteArgs_length]; exact hlu_w
      simp only [levelEnv]
      rw [tupleProbe_dispatch hlen_xsu (by rw [denoteArgs_length]) hku_lt hstack_len]
      by_cases hsame : vu = vt ∧ lengthArgs xsu = lengthArgs xst
      · rcases hsame with ⟨rfl, hlu⟩
        have hku_eq : ku = kt := by simp [ku, kt, wu, wt, hlu]
        simp only [stack, List.getElem_ofFn, hku_eq, ↓reduceIte, List.append_assoc]
        exact hhandler_u u hu xsu hpu hlu _ (by
          simp only [List.length_append, List.length_take, List.length_drop, List.length_ofFn, total]
          omega)
      · have hne_or : vu ≠ vt ∨ lengthArgs xsu ≠ lengthArgs xst := by tauto
        have hku_ne : ku ≠ kt := distinct_slot_of_ne hlu_A (by omega) hne_or
        simp only [stack, List.getElem_ofFn, hku_ne, ↓reduceIte, applyList_bot]
    · rw [applyListComb_apply, applyList_bot]
    · rw [applyListComb_apply, applyList_top]

/-- Simultaneous finite Bohm separation: for any closed pure beta-normal form `t` and any
finite list `others` of closed pure beta-normal forms with distinct denotations, there is a
pure SKJ combinator mapping `t` to `I`, every `u ∈ others` to `⊥`, `⊥` to `⊥`, and `TOP` to `TOP`. -/
theorem bohm_separate_finite (t : PureNormal 0) (others : List (PureNormal 0))
    (hdiff : ∀ u ∈ others, u.denote Fin.elim0 ≠ t.denote Fin.elim0) :
    ∃ sep : Behavior,
      ap sep (t.denote Fin.elim0) = I ∧
      (∀ u ∈ others, ap sep (u.denote Fin.elim0) = ⊥) ∧
      ap sep ⊥ = ⊥ ∧
      ap sep TOP = TOP := by
  let D := others.foldl (fun acc u => max acc u.depth) t.depth
  let A := others.foldl (fun acc u => max acc u.maxArity) t.maxArity + D
  have hD_t : t.depth ≤ D := by
    have hge : ∀ (l : List (PureNormal 0)) (a : Nat), a ≤ l.foldl (fun acc u => max acc u.depth) a := by
      intro l; induction l with
      | nil => intro a; exact le_rfl
      | cons _ _ ih => intro a; exact le_trans (le_max_left _ _) (ih _)
    exact hge others t.depth
  have hM_t : t.maxArity + D ≤ A := by
    have hge : ∀ (l : List (PureNormal 0)) (a : Nat), a ≤ l.foldl (fun acc u => max acc u.maxArity) a := by
      intro l; induction l with
      | nil => intro a; exact le_rfl
      | cons _ _ ih => intro a; exact le_trans (le_max_left _ _) (ih _)
    exact Nat.add_le_add_right (hge others t.maxArity) D
  have h0 : levelEnv A 0 = Fin.elim0 := funext fun i => Fin.elim0 i
  have hoth : ∀ u ∈ others, u.depth ≤ D ∧ u.maxArity + D ≤ A ∧
      u.denote (levelEnv A 0) ≠ t.denote (levelEnv A 0) := by
    intro u hu
    have hd : u.depth ≤ D := by
      have hmem : ∀ (l : List (PureNormal 0)) (a : Nat) (v : PureNormal 0),
          v ∈ l → v.depth ≤ l.foldl (fun acc w => max acc w.depth) a := by
        intro l; induction l with
        | nil => intro _ _ hv; cases hv
        | cons x xs ih =>
          intro a v hv
          rcases List.mem_cons.mp hv with rfl | hv'
          · have hge : ∀ (l' : List (PureNormal 0)) (b : Nat),
                b ≤ l'.foldl (fun acc w => max acc w.depth) b := by
              intro l'; induction l' with
              | nil => intro b; exact le_rfl
              | cons _ _ ihy => intro b; exact le_trans (le_max_left _ _) (ihy _)
            exact le_trans (le_max_right _ _) (hge xs _)
          · exact ih _ v hv'
      exact hmem others t.depth u hu
    have hm : u.maxArity + D ≤ A := by
      have hmem : ∀ (l : List (PureNormal 0)) (a : Nat) (v : PureNormal 0),
          v ∈ l → v.maxArity ≤ l.foldl (fun acc w => max acc w.maxArity) a := by
        intro l; induction l with
        | nil => intro _ _ hv; cases hv
        | cons x xs ih =>
          intro a v hv
          rcases List.mem_cons.mp hv with rfl | hv'
          · have hge : ∀ (l' : List (PureNormal 0)) (b : Nat),
                b ≤ l'.foldl (fun acc w => max acc w.maxArity) b := by
              intro l'; induction l' with
              | nil => intro b; exact le_rfl
              | cons _ _ ihy => intro b; exact le_trans (le_max_left _ _) (ihy _)
            exact le_trans (le_max_right _ _) (hge xs _)
          · exact ih _ v hv'
      exact Nat.add_le_add_right (hmem others t.maxArity u hu) D
    exact ⟨hd, hm, by rw [h0]; exact hdiff u hu⟩
  simpa only [h0] using bohm_sep_aux D A t others hD_t hM_t hoth

/-! ## Infinite-normal-form Scott-continuity obstruction -/

private def cb : Behavior := ap C B

private def iterCB : Nat → Behavior → Behavior
  | 0, a => a
  | n + 1, a => ap cb (iterCB n a)

private theorem unfold_cb_eq_iterCB : ∀ n : Nat, unfold cb n = iterCB n ⊥
  | 0 => rfl
  | n + 1 => congrArg (ap cb) (unfold_cb_eq_iterCB n)

private theorem iterCB_mono : ∀ (n : Nat) {a b : Behavior}, a ≤ b → iterCB n a ≤ iterCB n b
  | 0, _, _, h => h
  | n + 1, _, _, h => Behavior.app_mono le_rfl (iterCB_mono n h)

private theorem isNormal_iterCB_k : ∀ n : Nat, IsNormal (iterCB n K)
  | 0 => IsNormal.k
  | n + 1 => IsNormal.app_cb (isNormal_iterCB_k n)

private theorem iterCB_k_apply_id (n : Nat) : ap (iterCB (n + 1) K) I = iterCB n K := by
  apply Behavior.ext; intro x
  rw [iterCB, cb, c_app, b_app, Behavior.identity_apply]

private theorem iterCB_k_ne_id (n : Nat) : iterCB n K ≠ I := by
  induction n with
  | zero =>
    intro h
    have h1 := congrArg (fun f => ap (ap f I) ⊥) h
    rw [iterCB, Behavior.k_apply, Behavior.identity_apply, Behavior.identity_apply] at h1
    exact id_ne_bot h1
  | succ n ih =>
    intro h
    have h1 := congrArg (fun f => ap f I) h
    rw [iterCB_k_apply_id, Behavior.identity_apply] at h1
    exact ih h1

private theorem fixed_cb_eq_id : fixed cb = I := by
  rw [← leastFixedPoint_apply]
  exact Behavior.leastFixedPoint_cb

/-- No definable `(cast, test)` pair (`IsClosure cast`, `IsTest test`) can have exact
total fixed points equal to all closed pure beta-normal forms. -/
theorem no_testable_all_normal (cast test : Behavior)
    (hclos : IsClosure cast) (htest : IsTest test) :
    ¬ (∀ x : Behavior, (ap cast x = x ∧ Passes test x) ↔ IsNormal x) := by
  intro hall
  have hI : ap cast I = I ∧ Passes test I := (hall I).mpr IsNormal.identity
  have hne : ∃ n : Nat, ¬ ap test (unfold cb n) ≤ ⊥ := by
    by_contra hle
    push Not at hle
    have hbot : ap test (fixed cb) ≤ ⊥ := app_fixed_le_of_unfold test cb ⊥ hle
    rw [fixed_cb_eq_id, hI.2] at hbot
    exact id_ne_bot (le_bot_iff.mp hbot)
  rcases hne with ⟨n, hn⟩
  have hle_I : unfold cb n ≤ I := fixed_cb_eq_id ▸ unfold_le_fixed cb n
  have htn : ap test (unfold cb n) = I := by
    rcases htest.isSemi (unfold cb n) with h | h | h
    · exact (hn h.le).elim
    · exact h
    · have ht_le : ap test (unfold cb n) ≤ ap test I := Behavior.app_mono le_rfl hle_I
      rw [h, hI.2] at ht_le
      exact (Verdict.identity_ne_top (top_le_iff.mp ht_le)).elim
  let z := ap cast (unfold cb n)
  have hz_fix : ap cast z = z := hclos.idempotent (unfold cb n)
  have hz_le_I : z ≤ I := hI.1 ▸ Behavior.app_mono le_rfl hle_I
  have hz_pass : Passes test z := by
    have h1 : I ≤ ap test z := htn ▸ Behavior.app_mono le_rfl (hclos.extensive (unfold cb n))
    have h2 : ap test z ≤ I := hI.2 ▸ Behavior.app_mono le_rfl hz_le_I
    exact le_antisymm h2 h1
  have hz_norm : IsNormal z := (hall z).mp ⟨hz_fix, hz_pass⟩
  have hz_eq_I : z = I := isNormal_antichain hz_norm IsNormal.identity hz_le_I
  have hu_le : unfold cb n ≤ iterCB n K := by
    rw [unfold_cb_eq_iterCB]; exact iterCB_mono n bot_le
  have hu_fix : ap cast (iterCB n K) = iterCB n K := ((hall _).mpr (isNormal_iterCB_k n)).1
  have hI_le_u : I ≤ iterCB n K := by
    rw [← hz_eq_I, ← hu_fix]
    exact Behavior.app_mono le_rfl hu_le
  exact iterCB_k_ne_id n (isNormal_antichain IsNormal.identity (isNormal_iterCB_k n) hI_le_u).symm

/-- No definable equality test can separate all infinitely many closed pure beta-normal forms. -/
theorem no_eq_all_normal (eq : Behavior) :
    ¬ (∀ x y : Behavior, IsNormal x → IsNormal y →
        (x = y → ap (ap eq x) y = I) ∧ (x ≠ y → ap (ap eq x) y = ⊥)) := by
  intro heq
  have hII : ap (ap eq I) I = I := (heq I I IsNormal.identity IsNormal.identity).1 rfl
  have hne : ∃ n : Nat, ¬ ap (ap eq (unfold cb n)) I ≤ ⊥ := by
    by_contra hle
    push Not at hle
    let f : Behavior := ap (ap C eq) I
    have hf : ∀ x, ap f x = ap (ap eq x) I := fun x => c_app eq I x
    have hbot : ap f (fixed cb) ≤ ⊥ :=
      app_fixed_le_of_unfold f cb ⊥ fun n => by rw [hf]; exact hle n
    rw [hf, fixed_cb_eq_id, hII] at hbot
    exact id_ne_bot (le_bot_iff.mp hbot)
  rcases hne with ⟨n, hn⟩
  have hu_le : unfold cb n ≤ iterCB n K := by
    rw [unfold_cb_eq_iterCB]; exact iterCB_mono n bot_le
  have hu_bot : ap (ap eq (iterCB n K)) I = ⊥ :=
    (heq (iterCB n K) I (isNormal_iterCB_k n) IsNormal.identity).2 (iterCB_k_ne_id n)
  have hle_bot : ap (ap eq (unfold cb n)) I ≤ ⊥ :=
    hu_bot ▸ Behavior.app_mono (Behavior.app_mono le_rfl hu_le) le_rfl
  exact hn hle_bot

/-! ## Finite literal basis for hybrid `CodeShape` -/

/-- A finite literal basis of `n` closed behaviors with a `Testable (Fin n)` cast/test,
flat equality test, and finite enumerator. -/
structure LiteralBasis (n : Nat) where
  testable : TestingLogic.Testable (Fin n)
  cast_bot : ap testable.cast ⊥ = ⊥
  eq : Behavior
  enum : Behavior
  eq_spec : ∀ i j : Fin n,
    ap (ap eq (testable.encode i)) (testable.encode j) = if i = j then I else ⊥
  enum_spec : ∀ f : Behavior,
    (∀ i : Fin n, ap f (testable.encode i) ≤ ap enum f) ∧
    (∀ z : Behavior, (∀ i : Fin n, ap f (testable.encode i) ≤ z) → ap enum f ≤ z)

def foldJoin : List Behavior → Behavior
  | [] => ⊥
  | a :: as => a ⊔ foldJoin as

theorem foldJoin_le_iff {l : List Behavior} {z : Behavior} :
    foldJoin l ≤ z ↔ ∀ a ∈ l, a ≤ z := by
  induction l with
  | nil => simp [foldJoin]
  | cons a as ih =>
    rw [foldJoin, sup_le_iff, ih]
    simp only [List.mem_cons, forall_eq_or_imp]

theorem le_foldJoin {l : List Behavior} {a : Behavior} (h : a ∈ l) : a ≤ foldJoin l :=
  foldJoin_le_iff.mp le_rfl a h

theorem foldJoin_app (l : List Behavior) (x : Behavior) :
    ap (foldJoin l) x = foldJoin (l.map (fun a => ap a x)) := by
  induction l with
  | nil => exact Behavior.bot_apply x
  | cons a as ih => rw [foldJoin, List.map_cons, foldJoin, sup_app, ih]

theorem rawSemi_eq_id_iff (y : Behavior) : ap rawSemi y = I ↔ y ≤ I ∧ y ≠ ⊥ := by
  rw [rawSemi_eq_semiCandidate]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hnot
      have htop := semiCandidate_raise hnot
      exact Verdict.identity_ne_top (h.symm.trans htop)
    · intro hbot
      subst hbot
      have h0 : ap semiCandidate ⊥ = ⊥ := (semiCandidate_fixed_iff ⊥).mpr (.inl rfl)
      exact id_ne_bot (h.symm.trans h0)
  · rintro ⟨hle, hne⟩
    rcases semiCandidate_range y with h | h | h
    · exact (hne (le_bot_iff.mp (semiCandidate_extensive y |>.trans h.le))).elim
    · exact h
    · have htop := (semiCandidate_eq_top_iff y).mp h
      exact (htop hle).elim

/-- Build a `LiteralBasis L.length` from any nonempty nodup list of closed pure beta-normal
forms that each admit an upper-bound test `leTest`. -/
def literalBasisOfLeTests (L : List (PureNormal 0)) (hpos : 0 < L.length)
    (hnodup : (L.map (fun t => t.denote Fin.elim0)).Nodup)
    (hle : ∀ i : Fin L.length, ∃ leTest : Behavior,
      IsTest leTest ∧
      ap leTest ((L[i.val]).denote Fin.elim0) = I ∧
      ∀ x : Behavior, ap leTest x ≤ I ↔ x ≤ (L[i.val]).denote Fin.elim0) :
    LiteralBasis L.length := by
  classical
  let d : Fin L.length → Behavior := fun i => (L[i.val]).denote Fin.elim0
  have hd_inj : ∀ i j : Fin L.length, d i = d j → i = j := by
    intro i j hij
    have h1 := (List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨i.val, by simp⟩) (a₂ := ⟨j.val, by simp⟩) (by simpa [d] using hij)
    exact Fin.ext (Fin.mk.inj h1)
  have hsep_ex : ∀ i : Fin L.length, ∃ sep : Behavior,
      ap sep (d i) = I ∧
      (∀ j : Fin L.length, j ≠ i → ap sep (d j) = ⊥) ∧
      ap sep ⊥ = ⊥ ∧
      ap sep TOP = TOP := by
    intro i
    let others : List (PureNormal 0) :=
      (List.finRange L.length).filterMap fun j => if j = i then none else some (L[j.val])
    have hdiff : ∀ u ∈ others, u.denote Fin.elim0 ≠ d i := by
      intro u hu
      simp only [others, List.mem_filterMap] at hu
      rcases hu with ⟨j, _, hj⟩
      by_cases hji : j = i
      · rw [ite_eq_left hji] at hj; cases hj
      · rw [ite_eq_right hji] at hj
        injection hj with hueq
        subst hueq
        intro heq
        exact hji (hd_inj j i heq)
    obtain ⟨sep, hsi, hso, hsb, hst⟩ := bohm_separate_finite L[i.val] others hdiff
    refine ⟨sep, hsi, fun j hji => hso L[j.val] ?_, hsb, hst⟩
    simp only [others, List.mem_filterMap]
    exact ⟨j, List.mem_finRange j, by rw [ite_eq_right hji]⟩
  let sep : Fin L.length → Behavior := fun i => Classical.choose (hsep_ex i)
  have hsep : ∀ i, ap (sep i) (d i) = I ∧
      (∀ j, j ≠ i → ap (sep i) (d j) = ⊥) ∧ ap (sep i) ⊥ = ⊥ ∧ ap (sep i) TOP = TOP :=
    fun i => Classical.choose_spec (hsep_ex i)
  let sep' : Fin L.length → Behavior := fun i => Algebra.comp rawSemi (sep i)
  have hsep'_semi : ∀ i x, IsSemi (ap (sep' i) x) := fun i x => by
    rw [Behavior.comp_apply]; exact isSemi_rawSemi _
  have hsep'_self : ∀ i, ap (sep' i) (d i) = I := fun i => by
    rw [Behavior.comp_apply, (hsep i).1]
    exact (rawSemi_fixed_iff I).mpr (.inr (.inl rfl))
  have hsep'_ne : ∀ i j, j ≠ i → ap (sep' i) (d j) = ⊥ := fun i j hji => by
    rw [Behavior.comp_apply, (hsep i).2.1 j hji]
    exact (rawSemi_fixed_iff ⊥).mpr (.inl rfl)
  have hsep'_bot : ∀ i, ap (sep' i) ⊥ = ⊥ := fun i => by
    rw [Behavior.comp_apply, (hsep i).2.2.1]
    exact (rawSemi_fixed_iff ⊥).mpr (.inl rfl)
  have hsep'_top : ∀ i, ap (sep' i) TOP = TOP := fun i => by
    rw [Behavior.comp_apply, (hsep i).2.2.2]
    exact (rawSemi_fixed_iff TOP).mpr (.inr (.inr rfl))
  let leT : Fin L.length → Behavior := fun i => Classical.choose (hle i)
  have hleT : ∀ i, IsTest (leT i) ∧ ap (leT i) (d i) = I ∧ ∀ x, ap (leT i) x ≤ I ↔ x ≤ d i :=
    fun i => Classical.choose_spec (hle i)
  let testTerms : List Behavior := List.ofFn fun i : Fin L.length => ap (ap S (sep' i)) (leT i)
  let testL : Behavior := Algebra.comp rawSemi (foldJoin testTerms)
  let castTerms : List Behavior := List.ofFn fun i : Fin L.length =>
    Algebra.comp (Behavior.box (d i)) (sep' i)
  let castL : Behavior := closure (foldJoin castTerms)
  let eqTerms : List Behavior := List.ofFn fun i : Fin L.length =>
    Algebra.comp (ap (ap C B) (sep i)) (sep i)
  let eqL : Behavior := foldJoin eqTerms
  let enumTerms : List Behavior := List.ofFn fun i : Fin L.length => Behavior.box (d i)
  let enumL : Behavior := foldJoin enumTerms
  have htestL_apply : ∀ x, ap testL x =
      ap rawSemi (foldJoin (List.ofFn fun i => ap (ap (sep' i) x) (ap (leT i) x))) := by
    intro x
    rw [Behavior.comp_apply, foldJoin_app]
    congr 1; congr 1
    simp only [testTerms, List.map_ofFn]
    congr 1; funext i; exact Algebra.s_apply (D := Behavior) (sep' i) (leT i) x
  have hcast0_apply : ∀ x, ap (foldJoin castTerms) x =
      foldJoin (List.ofFn fun i => ap (ap (sep' i) x) (d i)) := by
    intro x
    rw [foldJoin_app]
    congr 1
    simp only [castTerms, List.map_ofFn]
    congr 1; funext i
    dsimp only [Function.comp]
    rw [Behavior.comp_apply, Behavior.box_apply]
  refine
    { testable :=
        { cast := castL
          test := testL
          encode := d
          isClosure := isClosure_closure _
          isTest := (isTest_iff _).mpr fun x => by
            rw [htestL_apply]; exact isSemi_rawSemi _
          test_bot := by
            rw [htestL_apply]
            have h0 : foldJoin (List.ofFn fun i => ap (ap (sep' i) ⊥) (ap (leT i) ⊥)) = ⊥ :=
              le_bot_iff.mp (foldJoin_le_iff.mpr fun a ha => by
                simp only [List.mem_ofFn] at ha
                rcases ha with ⟨i, rfl⟩
                rw [hsep'_bot, Behavior.bot_apply])
            rw [h0]; exact (rawSemi_fixed_iff ⊥).mpr (.inl rfl)
          test_top := by
            rw [htestL_apply]
            have htop : TOP ≤ foldJoin (List.ofFn fun i => ap (ap (sep' i) TOP) (ap (leT i) TOP)) := by
              have hmem : ap (ap (sep' ⟨0, hpos⟩) TOP) (ap (leT ⟨0, hpos⟩) TOP) ∈
                  List.ofFn fun i => ap (ap (sep' i) TOP) (ap (leT i) TOP) :=
                List.mem_ofFn.mpr ⟨⟨0, hpos⟩, rfl⟩
              have hval : ap (ap (sep' ⟨0, hpos⟩) TOP) (ap (leT ⟨0, hpos⟩) TOP) = TOP := by
                rw [hsep'_top, Behavior.top_apply]
              exact hval.ge.trans (le_foldJoin hmem)
            rw [top_le_iff.mp htop]
            exact (rawSemi_fixed_iff TOP).mpr (.inr (.inr rfl))
          total_iff := fun x => by
            constructor
            · rintro ⟨hfix, hpass⟩
              rw [Passes, htestL_apply, rawSemi_eq_id_iff] at hpass
              rcases hpass with ⟨hle_I, hne_bot⟩
              have hex : ∃ j : Fin L.length, ap (ap (sep' j) x) (ap (leT j) x) ≠ ⊥ := by
                by_contra hall
                push Not at hall
                apply hne_bot
                apply le_bot_iff.mp
                rw [foldJoin_le_iff]
                intro a ha
                simp only [List.mem_ofFn] at ha
                rcases ha with ⟨i, rfl⟩
                exact (hall i).le
              rcases hex with ⟨j, hj_ne⟩
              have hj_le : ap (ap (sep' j) x) (ap (leT j) x) ≤ I :=
                (le_foldJoin (List.mem_ofFn.mpr ⟨j, rfl⟩)).trans hle_I
              have hsepj : ap (sep' j) x = I := by
                rcases hsep'_semi j x with h | h | h
                · rw [h, Behavior.bot_apply] at hj_ne; exact (hj_ne rfl).elim
                · exact h
                · rw [h, Behavior.top_apply] at hj_le
                  exact (Verdict.identity_ne_top (top_le_iff.mp hj_le)).elim
              have hx_le : x ≤ d j := by
                rw [hsepj, Behavior.identity_apply] at hj_le
                exact ((hleT j).2.2 x).mp hj_le
              have hdj_le : d j ≤ x := by
                have hc0 : ap (foldJoin castTerms) x ≤ x := (closure_eq_iff _ x).mp hfix
                rw [hcast0_apply] at hc0
                have hmem : ap (ap (sep' j) x) (d j) ≤
                    foldJoin (List.ofFn fun i => ap (ap (sep' i) x) (d i)) :=
                  le_foldJoin (List.mem_ofFn.mpr ⟨j, rfl⟩)
                have hle_x := hmem.trans hc0
                rwa [hsepj, Behavior.identity_apply] at hle_x
              exact ⟨j, le_antisymm hx_le hdj_le⟩
            · rintro ⟨j, rfl⟩
              refine ⟨?_, ?_⟩
              · rw [closure_eq_iff, hcast0_apply, foldJoin_le_iff]
                intro a ha
                simp only [List.mem_ofFn] at ha
                rcases ha with ⟨i, rfl⟩
                by_cases hij : j = i
                · subst hij; rw [hsep'_self, Behavior.identity_apply]
                · rw [hsep'_ne i j hij, Behavior.bot_apply]; exact bot_le
              · rw [Passes, htestL_apply, rawSemi_eq_id_iff]
                refine ⟨foldJoin_le_iff.mpr fun a ha => ?_, ?_⟩
                · simp only [List.mem_ofFn] at ha
                  rcases ha with ⟨i, rfl⟩
                  by_cases hij : j = i
                  · subst hij; rw [hsep'_self, (hleT j).2.1, Behavior.identity_apply]
                  · rw [hsep'_ne i j hij, Behavior.bot_apply]; exact bot_le
                · intro hbot
                  have hmem : ap (ap (sep' j) (d j)) (ap (leT j) (d j)) ≤
                      foldJoin (List.ofFn fun i => ap (ap (sep' i) (d j)) (ap (leT i) (d j))) :=
                    le_foldJoin (List.mem_ofFn.mpr ⟨j, rfl⟩)
                  have hle_b := hmem.trans hbot.le
                  rw [hsep'_self, (hleT j).2.1, Behavior.identity_apply] at hle_b
                  exact id_ne_bot (le_bot_iff.mp hle_b) }
      cast_bot := by
        rw [closure_eq_iff, hcast0_apply, foldJoin_le_iff]
        intro a ha
        simp only [List.mem_ofFn] at ha
        rcases ha with ⟨i, rfl⟩
        rw [hsep'_bot, Behavior.bot_apply]
      eq := eqL
      enum := enumL
      eq_spec := fun i j => by
        have happly : ap (ap eqL (d i)) (d j) =
            foldJoin (List.ofFn fun k => ap (ap (sep k) (d i)) (ap (sep k) (d j))) := by
          rw [foldJoin_app, foldJoin_app]
          congr 1
          simp only [eqTerms, List.map_ofFn]
          congr 1; funext k
          dsimp only [Function.comp]
          rw [Behavior.comp_apply]
          have hc : ap (ap (ap C B) (sep k)) (ap (sep k) (d i)) = ap (ap B (ap (sep k) (d i))) (sep k) :=
            Algebra.c_apply (D := Behavior) B (sep k) (ap (sep k) (d i))
          rw [hc]
          exact Algebra.b_apply (D := Behavior) (ap (sep k) (d i)) (sep k) (d j)
        rw [happly]
        by_cases hij : i = j
        · subst hij
          rw [ite_eq_left rfl]
          apply le_antisymm
          · rw [foldJoin_le_iff]
            intro a ha; simp only [List.mem_ofFn] at ha; rcases ha with ⟨k, rfl⟩
            by_cases hki : i = k
            · subst hki; rw [(hsep i).1, Behavior.identity_apply]
            · rw [(hsep k).2.1 i hki, Behavior.bot_apply]; exact bot_le
          · have hmem : ap (ap (sep i) (d i)) (ap (sep i) (d i)) ≤
                foldJoin (List.ofFn fun k => ap (ap (sep k) (d i)) (ap (sep k) (d i))) :=
              le_foldJoin (List.mem_ofFn.mpr ⟨i, rfl⟩)
            rwa [(hsep i).1, Behavior.identity_apply] at hmem
        · rw [ite_eq_right hij]
          apply le_bot_iff.mp
          rw [foldJoin_le_iff]
          intro a ha; simp only [List.mem_ofFn] at ha; rcases ha with ⟨k, rfl⟩
          by_cases hik : i = k
          · subst hik
            have hji : j ≠ i := Ne.symm hij
            rw [(hsep i).1, (hsep i).2.1 j hji, Behavior.identity_apply]
          · rw [(hsep k).2.1 i hik, Behavior.bot_apply]
      enum_spec := fun f => by
        have happly : ap enumL f = foldJoin (List.ofFn fun i => ap f (d i)) := by
          rw [foldJoin_app]
          congr 1
          simp only [enumTerms, List.map_ofFn]
          congr 1; funext i
          dsimp only [Function.comp]
          exact Behavior.box_apply (d i) f
        rw [happly]
        exact ⟨fun i => le_foldJoin (List.mem_ofFn.mpr ⟨i, rfl⟩),
          fun z hz => foldJoin_le_iff.mpr fun a ha => by
            simp only [List.mem_ofFn] at ha; rcases ha with ⟨i, rfl⟩; exact hz i⟩ }

def kLeTest : Behavior :=
  Algebra.comp rawSemi (ap B (ap (Algebra.denote .box) TOP))

def fLeTest : Behavior :=
  Algebra.comp rawSemi (ap (Algebra.denote .box) TOP)

theorem rawSemi_le_id_iff (x : Behavior) : ap rawSemi x ≤ I ↔ x ≤ I := by
  rw [rawSemi_eq_semiCandidate]
  constructor
  · intro h
    by_contra hnot
    rw [semiCandidate_raise hnot] at h
    exact Verdict.identity_ne_top (top_le_iff.mp h)
  · intro h
    exact (Behavior.app_mono le_rfl h).trans (by
      rw [← rawSemi_eq_semiCandidate, (rawSemi_fixed_iff I).mpr (.inr (.inl rfl))])

/-- Concrete `LiteralBasis 3` for `{I, K, F}`. -/
def ikfLiteralBasis : LiteralBasis 3 :=
  let tI : PureNormal 0 := .lam (.head 0 .nil)
  let tK : PureNormal 0 := .lam (.lam (.head 1 .nil))
  let tF : PureNormal 0 := .lam (.lam (.head 0 .nil))
  have htI : tI.denote Fin.elim0 = I := by
    apply Behavior.ext; intro x
    rw [denote_lam_apply, denote_head, Behavior.identity_apply]; rfl
  have htK : tK.denote Fin.elim0 = K := by
    apply Behavior.ext; intro x; apply Behavior.ext; intro y
    rw [denote_lam_apply, denote_lam_apply, denote_head, Behavior.k_apply]; rfl
  have htF : tF.denote Fin.elim0 = falseSelector := by
    apply Behavior.ext; intro x; apply Behavior.ext; intro y
    rw [denote_lam_apply, denote_lam_apply, denote_head, Behavior.falseSelector_apply]; rfl
  have hIK : I ≠ K := by
    intro h; have h1 := congrArg (fun f => ap (ap f I) ⊥) h
    rw [Behavior.identity_apply, Behavior.identity_apply, Behavior.k_apply] at h1
    exact id_ne_bot h1.symm
  have hIF : I ≠ falseSelector := by
    intro h; have h1 := congrArg (fun f => ap (ap f ⊥) I) h
    rw [Behavior.identity_apply, Behavior.bot_apply, Behavior.falseSelector_apply] at h1
    exact id_ne_bot h1.symm
  have hKF : K ≠ falseSelector := by
    intro h; have h1 := congrArg (fun f => ap (ap f I) ⊥) h
    rw [Behavior.k_apply, Behavior.falseSelector_apply] at h1
    exact id_ne_bot h1
  literalBasisOfLeTests [tI, tK, tF] (by decide)
    (by simp [htI, htK, htF, hIK, hIF, hKF])
    (fun i => match i with
      | ⟨0, _⟩ =>
        ⟨rawSemi, isTest_rawSemi, by change ap rawSemi (tI.denote Fin.elim0) = I; rw [htI]; exact (rawSemi_fixed_iff I).mpr (.inr (.inl rfl)),
          fun x => by change ap rawSemi x ≤ I ↔ x ≤ tI.denote Fin.elim0; rw [htI]; exact rawSemi_le_id_iff x⟩
      | ⟨1, _⟩ => by
        refine ⟨kLeTest, (isTest_iff _).mpr fun x => ?_, ?_, fun x => ?_⟩
        · rw [kLeTest, Behavior.comp_apply]; exact isSemi_rawSemi _
        · change ap kLeTest (tK.denote Fin.elim0) = I
          rw [htK, kLeTest, Behavior.comp_apply]
          have h1 : ap (ap B (ap (Algebra.denote .box) TOP)) K = I := by
            apply Behavior.ext; intro a
            rw [b_app, Behavior.identity_apply]
            change ap (Behavior.box TOP) (ap K a) = a
            rw [Behavior.box_apply, Behavior.k_apply]
          rw [h1]; exact (rawSemi_fixed_iff I).mpr (.inr (.inl rfl))
        · change ap kLeTest x ≤ I ↔ x ≤ tK.denote Fin.elim0
          rw [htK, kLeTest, Behavior.comp_apply, rawSemi_le_id_iff]
          constructor
          · intro hle
            apply Algebra.le_of_app_le; intro a; apply Algebra.le_of_app_le; intro b
            change ap (ap x a) b ≤ ap (ap K a) b
            rw [Behavior.k_apply]
            have h1 := Behavior.app_mono hle (le_refl a)
            rw [b_app, Behavior.identity_apply] at h1
            change ap (Behavior.box TOP) (ap x a) ≤ a at h1
            rw [Behavior.box_apply] at h1
            exact (Behavior.app_mono le_rfl le_top).trans h1
          · intro hle
            apply Algebra.le_of_app_le; intro a
            change ap (ap (ap B (ap (Algebra.denote .box) TOP)) x) a ≤ ap I a
            rw [b_app, Behavior.identity_apply]
            change ap (Behavior.box TOP) (ap x a) ≤ a
            rw [Behavior.box_apply]
            exact (Behavior.app_mono (Behavior.app_mono hle le_rfl) le_rfl).trans
              (by rw [Behavior.k_apply])
      | ⟨2, _⟩ => by
        refine ⟨fLeTest, (isTest_iff _).mpr fun x => ?_, ?_, fun x => ?_⟩
        · rw [fLeTest, Behavior.comp_apply]; exact isSemi_rawSemi _
        · change ap fLeTest (tF.denote Fin.elim0) = I
          rw [htF, fLeTest, Behavior.comp_apply]
          have h1 : ap (ap (Algebra.denote .box) TOP) falseSelector = I := by
            apply Behavior.ext; intro b
            change ap (ap (Behavior.box TOP) falseSelector) b = ap I b
            rw [Behavior.box_apply, Behavior.falseSelector_apply, Behavior.identity_apply]
          rw [h1]; exact (rawSemi_fixed_iff I).mpr (.inr (.inl rfl))
        · change ap fLeTest x ≤ I ↔ x ≤ tF.denote Fin.elim0
          rw [htF, fLeTest, Behavior.comp_apply, rawSemi_le_id_iff]
          constructor
          · intro hle
            apply Algebra.le_of_app_le; intro a; apply Algebra.le_of_app_le; intro b
            change ap (ap x a) b ≤ ap (ap falseSelector a) b
            rw [Behavior.falseSelector_apply]
            have h1 := Behavior.app_mono hle (le_refl b)
            change ap (ap (Behavior.box TOP) x) b ≤ ap I b at h1
            rw [Behavior.box_apply, Behavior.identity_apply] at h1
            exact (Behavior.app_mono (Behavior.app_mono le_rfl le_top) le_rfl).trans h1
          · intro hle
            apply Algebra.le_of_app_le; intro b
            change ap (ap (Behavior.box TOP) x) b ≤ ap I b
            rw [Behavior.box_apply, Behavior.identity_apply]
            exact (Behavior.app_mono (Behavior.app_mono hle le_rfl) le_rfl).trans
              (by rw [Behavior.falseSelector_apply]))

/-- Finite join of all elements in a `LiteralBasis`. -/
def basisJoin {n : Nat} (basis : LiteralBasis n) : Behavior :=
  foldJoin (List.ofFn basis.testable.encode)

theorem encode_le_basisJoin {n : Nat} (basis : LiteralBasis n) (i : Fin n) :
    basis.testable.encode i ≤ basisJoin basis :=
  le_foldJoin (List.mem_ofFn.mpr ⟨i, rfl⟩)

theorem pureNormal_applyList_bot {m : Nat} :
    ∀ (t : PureNormal m) (k : Nat), t.lamCount ≤ k →
      applyList (t.denote (fun _ => ⊥)) (List.replicate k ⊥) = ⊥
  | .head v xs, k, _ => by
    rw [denote_head]
    have hbot : applyList (⊥ : Behavior) (denoteArgs (fun _ => ⊥) xs) = ⊥ := applyList_bot _
    rw [hbot, applyList_bot]
  | .lam b, 0, hk => by simp [lamCount] at hk
  | .lam b, k' + 1, hk => by
    rw [List.replicate_succ, applyList, denote_lam_apply]
    have hcons : (fun i : Fin (m + 1) => Fin.cases (motive := fun _ => Behavior) ⊥ (fun _ => ⊥) i) =
        fun _ => ⊥ := by
      funext j; cases j using Fin.cases <;> rfl
    rw [hcons]
    exact pureNormal_applyList_bot b k' (by simp [lamCount] at hk; omega)

/-- Any finite join of closed pure beta-normal forms is strictly below `TOP`. -/
theorem not_top_le_foldJoin_pureNormal (L : List (PureNormal 0)) :
    ¬ TOP ≤ foldJoin (L.map (fun t => t.denote Fin.elim0)) := by
  let M : Nat := L.foldr (fun t acc => max t.lamCount acc) 0
  have hM : ∀ t ∈ L, t.lamCount ≤ M := by
    intro t ht
    induction L with
    | nil => cases ht
    | cons a as ih =>
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact Nat.le_max_left _ _
      · exact le_trans (ih ht) (Nat.le_max_right _ _)
  have happly : ∀ xs : List (PureNormal 0),
      (∀ t ∈ xs, t.lamCount ≤ M) →
      applyList (foldJoin (xs.map (fun t => t.denote Fin.elim0))) (List.replicate M ⊥) = ⊥ := by
    intro xs hxs
    induction xs with
    | nil => exact applyList_bot _
    | cons a as ih =>
      rw [List.map_cons, foldJoin]
      have hsup : ∀ u v : Behavior, ∀ args : List Behavior,
          applyList (u ⊔ v) args = applyList u args ⊔ applyList v args := by
        intro u v args
        induction args generalizing u v with
        | nil => rfl
        | cons x rest ihr =>
          rw [applyList, applyList, applyList, sup_app, ihr]
      rw [hsup]
      have ha : applyList (a.denote Fin.elim0) (List.replicate M ⊥) = ⊥ := by
        have hzero : (Fin.elim0 : Fin 0 → Behavior) = fun _ => ⊥ := by
          funext i; exact Fin.elim0 i
        rw [hzero]
        exact pureNormal_applyList_bot a M (hxs a (List.mem_cons_self ..))
      rw [ha, ih (fun t ht => hxs t (List.mem_cons_of_mem _ ht)), sup_idem]
  intro htop
  have hmono : ∀ u v : Behavior, u ≤ v → ∀ args : List Behavior,
      applyList u args ≤ applyList v args := by
    intro u v huv args
    induction args generalizing u v with
    | nil => exact huv
    | cons x rest ihr => exact ihr _ _ (Behavior.app_mono huv le_rfl)
  have hle := hmono TOP _ htop (List.replicate M ⊥)
  rw [applyList_top, happly L hM] at hle
  exact id_ne_bot (le_bot_iff.mp (le_top.trans hle))

theorem not_top_le_ikfBasisJoin : ¬ TOP ≤ basisJoin ikfLiteralBasis := by
  have hlist : List.ofFn ikfLiteralBasis.testable.encode =
      ([PureNormal.lam (.head 0 .nil), PureNormal.lam (.lam (.head 1 .nil)),
        PureNormal.lam (.lam (.head 0 .nil))] : List (PureNormal 0)).map
        (fun t => t.denote Fin.elim0) := by
    rfl
  rw [basisJoin, hlist]
  exact not_top_le_foldJoin_pureNormal _

/-! ## Upper-bound tests (`leTest`) for all `k`-ary projections and standard combinators -/

/-- Wrap a `PureNormal m` in `m` outer lambdas to obtain a closed `PureNormal 0`. -/
def wrapLams : ∀ {m : Nat}, PureNormal m → PureNormal 0
  | 0, t => t
  | _ + 1, t => wrapLams (.lam t)

/-- Closed `k`-ary projection `λ x_0 ... x_{k-1}. x_{k-1-i}` (de Bruijn index `i`). -/
def projNormal (k : Nat) (i : Fin k) : PureNormal 0 :=
  wrapLams (.head i .nil)

private theorem applyList_wrapLams : ∀ {m : Nat} (t : PureNormal m) (args : List Behavior)
    (hlen : args.length = m),
    applyList ((wrapLams t).denote Fin.elim0) args = t.denote (fun i => args[m - 1 - i.val]'(by omega))
  | 0, t, [], _ => by
    change t.denote Fin.elim0 = _
    congr 1; funext i; exact Fin.elim0 i
  | m + 1, t, args, hlen => by
    have hne : args ≠ [] := by intro h; simp [h] at hlen
    have happ := (List.dropLast_append_getLast hne).symm
    have hinit : args.dropLast.length = m := by simp [hlen]
    conv_lhs => rw [wrapLams, happ, applyList_append, applyList_wrapLams (.lam t) args.dropLast hinit,
      applyList, applyList, denote_lam_apply]
    congr 1
    funext j
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.cases_zero, Fin.val_zero, Nat.sub_zero]
      rw [List.getLast_eq_getElem]
      congr 1; simp [hlen]
    | succ j' =>
      simp only [Fin.cases_succ, Fin.val_succ]
      rw [List.getElem_dropLast]
      congr 1; omega

private theorem applyList_le_of_le_all : ∀ (k : Nat) (x y : Behavior),
    (∀ args : List Behavior, args.length = k → applyList x args ≤ applyList y args) → x ≤ y
  | 0, x, y, h => h [] rfl
  | k + 1, x, y, h => by
    apply Algebra.le_of_app_le; intro a
    exact applyList_le_of_le_all k (ap x a) (ap y a) fun rest hlen =>
      h (a :: rest) (by simp [hlen])

private theorem applyList_mono_getElem : ∀ {x y : Behavior} (_hxy : x ≤ y)
    {xs ys : List Behavior} (hlen : xs.length = ys.length)
    (_h : ∀ j (hj : j < xs.length), xs[j] ≤ ys[j]'(by omega)),
    applyList x xs ≤ applyList y ys
  | _, _, hxy, [], [], _, _ => hxy
  | _, _, hxy, _ :: _, _ :: _, hlen, h =>
    applyList_mono_getElem (Behavior.app_mono hxy (h 0 (Nat.zero_lt_succ _)))
      (Nat.succ.inj hlen) fun j hj => h (j + 1) (Nat.succ_lt_succ hj)

/-- Upper-bound test `ap (projLeTest k i) x ≤ I ↔ x ≤ (projNormal k i).denote Fin.elim0`
for any `k`-ary projection (`k ≥ 1`, `i : Fin k`). -/
def projLeTest (k : Nat) (i : Fin k) : Behavior :=
  Algebra.comp rawSemi
    (Algebra.comp (ap B (applyListComb (List.replicate i.val TOP)))
      (applyListComb (List.replicate (k - 1 - i.val) TOP)))

theorem projLeTest_spec (k : Nat) (i : Fin k) :
    IsTest (projLeTest k i) ∧
    ap (projLeTest k i) ((projNormal k i).denote Fin.elim0) = I ∧
    ∀ x : Behavior, ap (projLeTest k i) x ≤ I ↔ x ≤ (projNormal k i).denote Fin.elim0 := by
  let before := k - 1 - i.val
  let after := i.val
  have hba : before + 1 + after = k := by omega
  have hextract : ∀ x a : Behavior,
      ap (ap (Algebra.comp (ap B (applyListComb (List.replicate after TOP)))
        (applyListComb (List.replicate before TOP))) x) a =
      applyList x (List.replicate before TOP ++ a :: List.replicate after TOP) := by
    intro x a
    rw [Behavior.comp_apply, b_app, applyListComb_apply, applyListComb_apply, applyList_append,
      applyList]
  have hproj : ∀ (args : List Behavior) (hlen : args.length = k),
      applyList ((projNormal k i).denote Fin.elim0) args = args[before]'(by omega) := by
    intro args hlen
    have h := applyList_wrapLams (.head i .nil) args hlen
    simpa only [projNormal, denote_head, denoteArgs, applyList, before] using h
  have hproj_id : ap (Algebra.comp (ap B (applyListComb (List.replicate after TOP)))
      (applyListComb (List.replicate before TOP))) ((projNormal k i).denote Fin.elim0) = I := by
    apply Behavior.ext; intro a
    rw [hextract, Behavior.identity_apply,
      hproj _ (by simp [before, after]; omega)]
    rw [List.getElem_append_right (by simp)]
    simp
  refine ⟨(isTest_iff _).mpr fun x => by rw [projLeTest, Behavior.comp_apply]; exact isSemi_rawSemi _,
    ?_, fun x => ?_⟩
  · rw [projLeTest, Behavior.comp_apply, hproj_id]
    exact (rawSemi_fixed_iff I).mpr (.inr (.inl rfl))
  · rw [projLeTest, Behavior.comp_apply, rawSemi_le_id_iff]
    constructor
    · intro hle
      apply applyList_le_of_le_all k x _
      intro args hlen
      rw [hproj args hlen]
      have h1 := Behavior.app_mono hle (le_refl (args[before]'(by omega)))
      rw [hextract, Behavior.identity_apply] at h1
      refine (applyList_mono_getElem le_rfl (by simp [before, after]; omega) fun j hj => ?_).trans h1
      by_cases hlt : j < before
      · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
        exact le_top
      · by_cases heq : j = before
        · subst heq
          rw [List.getElem_append_right (by simp)]
          simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_replicate, List.getElem_cons, show j - before ≠ 0 by omega,
            ↓reduceDIte, List.getElem_replicate]
          exact le_top
    · intro hle
      apply Algebra.le_of_app_le; intro a
      change ap (ap (Algebra.comp (ap B (applyListComb (List.replicate after TOP)))
        (applyListComb (List.replicate before TOP))) x) a ≤ ap I a
      rw [hextract, Behavior.identity_apply]
      have h1 := applyList_mono_getElem hle rfl (fun _ _ => le_rfl)
        (xs := List.replicate before TOP ++ a :: List.replicate after TOP)
      rw [hproj _ (by simp [before, after]; omega), List.getElem_append_right (by simp)] at h1
      simpa using h1

/-- Upper-bound test for `C` (`λ f x y. f y x`): `x ≤ C ↔ B C x ≤ I`. -/
def cLeTest : Behavior := Algebra.comp rawSemi (ap B C)

theorem cLeTest_spec :
    IsTest cLeTest ∧ ap cLeTest C = I ∧ ∀ x : Behavior, ap cLeTest x ≤ I ↔ x ≤ C := by
  have hC : ap (ap B C) C = I := by
    apply Behavior.ext; intro f; apply Behavior.ext; intro x; apply Behavior.ext; intro y
    rw [b_app, Behavior.identity_apply, c_app, c_app]
  refine ⟨(isTest_iff _).mpr fun x => by rw [cLeTest, Behavior.comp_apply]; exact isSemi_rawSemi _,
    by rw [cLeTest, Behavior.comp_apply, hC]; exact (rawSemi_fixed_iff I).mpr (.inr (.inl rfl)),
    fun x => ?_⟩
  rw [cLeTest, Behavior.comp_apply, rawSemi_le_id_iff]
  constructor
  · intro hle
    apply Algebra.le_of_app_le; intro f; apply Algebra.le_of_app_le; intro a; apply Algebra.le_of_app_le; intro b
    have h1 := Behavior.app_mono (Behavior.app_mono (Behavior.app_mono hle (le_refl f)) (le_refl b)) (le_refl a)
    rw [b_app, Behavior.identity_apply, c_app] at h1
    change ap (ap (ap x f) a) b ≤ ap (ap (ap C f) a) b
    rwa [c_app]
  · intro hle
    apply Algebra.le_of_app_le; intro f; apply Algebra.le_of_app_le; intro a; apply Algebra.le_of_app_le; intro b
    change ap (ap (ap (ap (ap B C) x) f) a) b ≤ ap (ap (ap I f) a) b
    rw [b_app, c_app, Behavior.identity_apply]
    have h1 := Behavior.app_mono (Behavior.app_mono (Behavior.app_mono hle (le_refl f)) (le_refl b)) (le_refl a)
    rwa [c_app] at h1

/-- Upper-bound test for `CI` (`box = λ x f. f x`): `x ≤ CI ↔ C x ≤ I`. -/
def ciLeTest : Behavior := Algebra.comp rawSemi C

theorem ciLeTest_spec :
    IsTest ciLeTest ∧ ap ciLeTest (Algebra.denote .box) = I ∧
    ∀ x : Behavior, ap ciLeTest x ≤ I ↔ x ≤ Algebra.denote .box := by
  have hCI : ap C (Algebra.denote .box) = I := by
    apply Behavior.ext; intro f; apply Behavior.ext; intro a
    rw [c_app, Behavior.identity_apply]; exact Behavior.box_apply a f
  refine ⟨(isTest_iff _).mpr fun x => by rw [ciLeTest, Behavior.comp_apply]; exact isSemi_rawSemi _,
    by rw [ciLeTest, Behavior.comp_apply, hCI]; exact (rawSemi_fixed_iff I).mpr (.inr (.inl rfl)),
    fun x => ?_⟩
  rw [ciLeTest, Behavior.comp_apply, rawSemi_le_id_iff]
  constructor
  · intro hle
    apply Algebra.le_of_app_le; intro a; apply Algebra.le_of_app_le; intro f
    have h1 := Behavior.app_mono (Behavior.app_mono hle (le_refl f)) (le_refl a)
    rw [c_app, Behavior.identity_apply] at h1
    change ap (ap x a) f ≤ ap (Behavior.box a) f
    rwa [Behavior.box_apply]
  · intro hle
    apply Algebra.le_of_app_le; intro f; apply Algebra.le_of_app_le; intro a
    change ap (ap (ap C x) f) a ≤ ap (ap I f) a
    rw [c_app, Behavior.identity_apply]
    have h1 := Behavior.app_mono (Behavior.app_mono hle (le_refl a)) (le_refl f)
    change ap (ap x a) f ≤ ap (Behavior.box a) f at h1
    rwa [Behavior.box_apply] at h1

end Hstar.Oracle.BohmSeparation
