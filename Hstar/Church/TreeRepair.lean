module

public import Hstar.Church.NumeralData
public import Hstar.Church.NumeralJoins
public import Hstar.Hereditary.ProbeFrames
import Hstar.Hereditary.Forwarding
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.SetLike

/-!
# Finite Church-tree repair

Extra answer binders have no Church type. A surviving base or iterator
head must forward exactly those binders, in order, after its typed arguments.
-/

@[expose] public section

namespace Hstar.ChurchNumeral

open Observation (Behavior)
open Observation.Behavior
open Hereditary.Forwarding

inductive Role where
  | localVar
  | base
  | iterator
  deriving DecidableEq

def roundTree : (fuel : Nat) → {m : Nat} → Bohm m → (Fin m → Role) → List (Fin m) → Tree
  | 0, _, _, _, _ => .bot
  | fuel + 1, _, b, role, pending =>
    let check := fun a i => etaCompare fuel a i []
    match b with
    | .bot => .bot
    | .top => .top
    | .join a b => .join (roundTree fuel a role pending) (roundTree fuel b role pending)
    | .lam b => roundTree fuel b (Fin.cases .localVar role) (pending.map Fin.succ ++ [0])
    | .kon b => roundTree fuel (b.rename Fin.succ) (Fin.cases .localVar role) (pending.map Fin.succ ++ [0])
    | .head i args =>
      match role i, args with
      | .base, args => if args.test check pending then .zero else .top
      | .iterator, .cons a rest =>
        if rest.test check pending then .succ (roundTree fuel a role []) else .top
      | _, _ => .top

def Tree.value (t : Tree) (h x : Behavior) : Behavior :=
  t.body.denote (Fin.cases x (Fin.cases h Fin.elim0))

theorem Tree.value_bot (h x : Behavior) : Tree.bot.value h x = ⊥ := denote_bottom
theorem Tree.value_top (h x : Behavior) : Tree.top.value h x = ⊤ := denote_top
theorem Tree.value_zero (h x : Behavior) : Tree.zero.value h x = x := rfl
theorem Tree.value_succ (t : Tree) (h x : Behavior) : (Tree.succ t).value h x = app h (t.value h x) := rfl
theorem Tree.value_join (a b : Tree) (h x : Behavior) :
    (Tree.join a b).value h x = a.value h x ⊔ b.value h x := rfl

def liftedIterator (r s h : Behavior) : Behavior := Algebra.comp s (Algebra.comp h r)

theorem liftedIterator_apply (r s h x : Behavior) :
    app (liftedIterator r s h) x = app s (app h (app r x)) := by
  rw [liftedIterator, Observation.Behavior.comp_apply, Observation.Behavior.comp_apply]

def RoleEnv {m : Nat} (role : Fin m → Role) (env : Fin m → Behavior) (r s h x : Behavior) : Prop :=
  ∀ i, match role i with
    | .localVar => True
    | .base => env i = app s x
    | .iterator => env i = liftedIterator r s h

theorem RoleEnv.bind {m : Nat} {role : Fin m → Role} {env : Fin m → Behavior}
    {r s h x : Behavior} (he : RoleEnv role env r s h x) (v : Behavior) :
    RoleEnv (Fin.cases .localVar role) (Fin.cases v env) r s h x :=
  fun i => Fin.cases trivial he i

private theorem roundTree_bound (fuel : Nat) {m : Nat} (b : Bohm m)
    (role : Fin m → Role) (pending : List (Fin m)) (env : Fin m → Behavior)
    {r s : Behavior} (hadm : Algebra.Admissible r s) (h x : Behavior)
    (he : RoleEnv role env r s h x) (hw : b.weight ≤ fuel) :
    AnswerBound s (pending.map env) (b.denote env) ((roundTree fuel b role pending).value h x) := by
  induction fuel generalizing m with
  | zero => have := b.weight_pos; omega
  | succ fuel ih =>
    cases b with
    | bot => rw [Bohm.denote_bot]; exact Or.inl _root_.bot_le
    | top => exact Or.inr (Tree.value_top _ _)
    | join a b =>
      rw [roundTree, Tree.value_join, Bohm.denote_join]
      change a.weight + b.weight + 1 ≤ fuel + 1 at hw
      exact (ih a role pending env he (by omega)).join (ih b role pending env he (by omega))
    | lam b =>
      rw [roundTree]
      apply AnswerBound.abstract
      intro y
      rw [Bohm.denote_lam_apply, ← eta_values_extend env y pending]
      exact ih b _ _ _ (he.bind y) (by change b.weight + 1 ≤ fuel + 1 at hw; omega)
    | kon b =>
      rw [roundTree]
      apply AnswerBound.abstract
      intro y
      rw [Bohm.denote_kon_apply, ← eta_values_extend env y pending]
      have h' := ih (b.rename Fin.succ) _ (pending.map Fin.succ ++ [0]) _ (he.bind y)
        (by rw [Bohm.weight_rename]; change b.weight + 1 ≤ fuel + 1 at hw; omega)
      rwa [Bohm.denote_rename] at h'
    | head i args =>
      have hi := he i
      cases hr : role i with
      | localVar => simp only [roundTree, hr]; exact Or.inr (Tree.value_top _ _)
      | base =>
        simp only [hr] at hi
        simp only [roundTree, hr]
        split
        · rename_i hc
          rw [Tree.value_zero, Bohm.denote_head_values, hi]
          exact Or.inl (applyList_mono₂ le_rfl (args.test_eta_sound fuel pending env hc))
        · exact Or.inr (Tree.value_top _ _)
      | iterator =>
        simp only [hr] at hi
        cases args with
        | nil => simp only [roundTree, hr]; exact Or.inr (Tree.value_top _ _)
        | cons a rest =>
          simp only [roundTree, hr]
          split
          · rename_i hc
            have hw' : a.weight + rest.weight + 1 + 1 ≤ fuel + 1 := hw
            let t := roundTree fuel a role []
            have hb := ih a role [] env he (by omega)
            have hrb : app r (a.denote env) ≤ t.value h x := by
              rcases hb with hb | hb
              · exact (app_mono le_rfl hb).trans ((Algebra.admissible_iff _ _).mp hadm _)
              · rw [show t.value h x = ⊤ from hb]; exact _root_.le_top
            rw [Tree.value_succ, Bohm.denote_head_values, hi]
            change AnswerBound s _ (applyList (app (liftedIterator r s h) (a.denote env)) (rest.values env)) _
            rw [liftedIterator_apply]
            exact Or.inl (applyList_mono₂ (app_mono le_rfl (app_mono le_rfl hrb))
              (rest.test_eta_sound fuel pending env hc))
          · exact Or.inr (Tree.value_top _ _)

def baseEntry (p : Layout) (rank : Nat) (x : Behavior) : Encoded p where
  value := app (sectionMap (p := p) rank) x
  arity := 0
  rank := rank + 1
  tag := none
  marker_arity h := False.elim (h rfl)
  payload _ := x
  apply_exact xs h := by
    obtain rfl := List.length_eq_zero_iff.mp h
    rfl

def iteratorEntry (p : Layout) (rank : Nat) (h : Behavior) : Encoded p where
  value := liftedIterator (retract (p := p) rank) (sectionMap (p := p) rank) h
  arity := 1
  rank := rank + 1
  tag := none
  marker_arity h := False.elim (h rfl)
  payload xs := app h (observe (p := p) rank none (xs.headD ⊥))
  apply_exact xs hx := by
    cases xs with
    | nil => cases hx
    | cons x xs =>
      have he : xs = [] := List.length_eq_zero_iff.mp (Nat.succ.inj hx)
      subst xs
      change app (liftedIterator (retract (p := p) rank) (sectionMap (p := p) rank) h) x = _
      rw [liftedIterator_apply]
      rfl

def EncodedRoleEnv {p : Layout} {m : Nat} (role : Fin m → Role)
    (env : Fin m → Encoded p) (rank : Nat) (h x : Behavior) : Prop :=
  ∀ i, match role i with
    | .localVar => (env i).tag ≠ none
    | .base => env i = baseEntry p rank x
    | .iterator => env i = iteratorEntry p rank h

private theorem roundTree_lower (fuel : Nat) {p : Layout} {m : Nat}
    (b : Bohm m) (role : Fin m → Role) (pending : List (Fin m))
    (env : Fin m → Encoded p) (rank : Nat) (w : Fin p.worlds)
    (frame : Frame env 1 fuel rank w pending) (h x : Behavior)
    (he : EncodedRoleEnv role env rank h x) (hw : b.weight ≤ fuel) :
    (roundTree fuel b role pending).value h x ≤
      applyList (b.denote (fun i => (env i).value)) ((probeStack rank w none).drop pending.length) := by
  induction fuel generalizing m w with
  | zero => have := b.weight_pos; omega
  | succ fuel ih =>
    cases b with
    | bot => rw [roundTree, Tree.value_bot]; exact _root_.bot_le
    | top => rw [Bohm.denote_top, applyList_top]; exact _root_.le_top
    | join a b =>
      rw [roundTree, Tree.value_join, Bohm.denote_join, applyList_sup]
      change a.weight + b.weight + 1 ≤ fuel + 1 at hw
      exact sup_le_sup
        (ih a role pending env w (frame.smaller (Nat.le_succ _)) he (by omega))
        (ih b role pending env w (frame.smaller (Nat.le_succ _)) he (by omega))
    | lam b =>
      rw [roundTree, frame.probe_cons none, applyList, Bohm.denote_lam_apply]
      have hh := ih b (Fin.cases .localVar role) (pending.map Fin.succ ++ [0])
        frame.nextEnv w frame.bind (fun i => Fin.cases (by simp [Frame.nextEnv, markerEntry]) he i)
        (by change b.weight + 1 ≤ fuel + 1 at hw; omega)
      have hf : (fun i => (frame.nextEnv i).value) =
          Fin.cases (frame.nextEnv 0).value (fun i => (env i).value) := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      rwa [hf] at hh
    | kon b =>
      rw [roundTree, frame.probe_cons none, applyList, Bohm.denote_kon_apply]
      have hh := ih (b.rename Fin.succ) (Fin.cases .localVar role) (pending.map Fin.succ ++ [0])
        frame.nextEnv w frame.bind (fun i => Fin.cases (by simp [Frame.nextEnv, markerEntry]) he i)
        (by rw [Bohm.weight_rename]; change b.weight + 1 ≤ fuel + 1 at hw; omega)
      rwa [Bohm.denote_rename] at hh
    | head i bs =>
      rw [Bohm.denote_head_values]
      let xs := bs.values (fun j => (env j).value)
      have hl : xs.length = bs.elems.length := by simp only [xs, BohmArgs.values_elems, List.length_map]
      have hb : bs.weight + 1 ≤ fuel + 1 := hw
      have hbs := bs.length_le_weight
      have ha := frame.envArity i
      have hwidth := frame.width
      have hk : pending.length + (env i).arity ≤ p.width := by omega
      change _ ≤ applyList (applyList (env i).value xs) ((probeStack rank w none).drop pending.length)
      by_cases hn : xs.length = pending.length + (env i).arity
      · obtain ⟨fields, hfields, hvalue⟩ := (env i).aligned xs rank w none pending.length hk hn
        rw [hvalue]
        have reject (bs' : BohmArgs m) (hweight : bs'.weight ≤ fuel)
            (hlen : bs'.elems.length = pending.length)
            (hfail : bs'.test (fun a j => etaCompare fuel a j []) pending = false)
            (hfields' : (List.ofFn fields).reverse =
              bs'.values (fun i => (env i).value) ++ (markers rank w).drop pending.length) :
            guardValue (guards p (rank + 1)) w fields = ⊤ := by
          apply frame.guard_error bs' hlen hfail fields hfields' rank
          intro child hm j hj hf
          have hc := bs'.weight_le_of_mem child hm
          apply observe_failed_eta fuel child j env 1 rank (by omega)
            (by have := frame.worlds; omega) ((Nat.le_succ _).trans frame.rank_le)
            (fun j => (Nat.le_succ _).trans (frame.envRank j)) frame.envArity
            frame.distinct hj (hc.trans hweight) hf
        have hrole := he i
        cases hr : role i with
        | localVar =>
          simp only [hr] at hrole
          simp [answer, hrole]
        | base =>
          simp only [hr] at hrole
          rw [hrole] at hn hfields ⊢
          change xs.length = pending.length + 0 at hn
          have hfields' : (List.ofFn fields).reverse =
              bs.values (fun i => (env i).value) ++ (markers rank w).drop pending.length := by
            simpa only [baseEntry, List.drop_zero, xs] using hfields
          simp only [roundTree, hr, baseEntry, answer, ↓reduceIte]
          split
          · rw [Tree.value_zero]; exact le_sup_left
          · rename_i hf
            have hfalse : bs.test (fun a j => etaCompare fuel a j []) pending = false :=
              Bool.eq_false_iff.mpr hf
            rw [reject bs (by omega) (by omega) hfalse hfields', sup_top_eq]
            exact _root_.le_top
        | iterator =>
          simp only [hr] at hrole
          rw [hrole] at hn hfields ⊢
          change xs.length = pending.length + 1 at hn
          cases bs with
          | nil => simp only [BohmArgs.elems, List.length_nil] at hl; omega
          | cons a bs =>
            have hb' : a.weight + bs.weight + 1 + 1 ≤ fuel + 1 := hb
            have hlen : bs.elems.length = pending.length := by
              change xs.length = bs.elems.length + 1 at hl
              omega
            have hfields' : (List.ofFn fields).reverse =
                bs.values (fun i => (env i).value) ++ (markers rank w).drop pending.length := hfields
            simp only [roundTree, hr, iteratorEntry, answer, ↓reduceIte]
            split
            · rw [Tree.value_succ]
              have hp := a.weight_pos
              obtain ⟨u, hu⟩ := frame.restart (g := fuel) (rank' := rank) (by omega)
                (Nat.le_succ _) ((Nat.le_succ _).trans frame.rank_le)
              have hchild := ih a role [] env u hu he (by omega)
              simp only [List.length_nil, List.drop_zero] at hchild
              have hlower := hchild.trans (observe_lower rank none _ u)
              change app h ((roundTree fuel a role []).value h x) ≤
                app h (observe (p := p) rank none (a.denote (fun i => (env i).value))) ⊔ _
              exact (app_mono le_rfl hlower).trans le_sup_left
            · rename_i hf
              have hfalse : bs.test (fun a j => etaCompare fuel a j []) pending = false :=
                Bool.eq_false_iff.mpr hf
              rw [reject bs (by omega) hlen hfalse hfields', sup_top_eq]
              exact _root_.le_top
      · rw [(env i).unaligned xs rank w none pending.length hk (by omega) hn]
        exact _root_.le_top

def churchRoles : Fin 2 → Role := Fin.cases .base (Fin.cases .iterator Fin.elim0)

def finiteTree (b : Bohm 0) : Tree :=
  let body := b.etaBody 2
  roundTree body.weight body churchRoles []

private theorem church_body (b : Bohm 0) (h x : Behavior) :
    (b.etaBody 2).denote (Fin.cases x (Fin.cases h Fin.elim0)) =
      app (app (b.denote Fin.elim0) h) x :=
  Bohm.denote_etaBody b 2 _

/-- Every finite normal Church source has an exact finite typed output.
One admissible pair witnesses the lower bound for the whole repair. -/
theorem raw_finiteTree (b : Bohm 0) :
    app raw (b.denote Fin.elim0) = (finiteTree b).term.denote Fin.elim0 := by
  let body := b.etaBody 2
  let fuel := body.weight
  let p : Layout := ⟨fuel + 1, fuel + 2⟩
  let t := finiteTree b
  let f := b.denote Fin.elim0
  apply le_antisymm
  · apply (raw_head_le_iff f (t.term.denote Fin.elim0) []).mpr
    intro r s hrs
    apply le_of_app_le
    intro h
    apply le_of_app_le
    intro x
    change app (app (app (Hereditary.action typeCode r s).1 f) h) x ≤ app (app (t.term.denote Fin.elim0) h) x
    rw [transport_apply, Tree.term_apply]
    let env : Fin 2 → Behavior := Fin.cases (app s x) (Fin.cases (liftedIterator r s h) Fin.elim0)
    have he : RoleEnv churchRoles env r s h x :=
      fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i
    have hr := roundTree_bound fuel body churchRoles [] env hrs h x he le_rfl
    change (b.etaBody 2).denote env ≤ app s (t.value h x) ∨ t.value h x = ⊤ at hr
    rw [church_body] at hr
    rcases hr with hr | ht
    · exact (app_mono le_rfl hr).trans ((Algebra.admissible_iff _ _).mp hrs _)
    · change _ ≤ t.value h x
      rw [ht]
      exact _root_.le_top
  · let r := retract (p := p) fuel
    let s := sectionMap (p := p) fuel
    have hp : 0 < p.worlds := by simp [p]
    have hadm : Algebra.Admissible r s := admissible_retract_sectionMap hp fuel
    apply le_trans ?_ (Hereditary.transport_le_raw typeCode hadm f)
    apply le_of_app_le
    intro h
    apply le_of_app_le
    intro x
    rw [Tree.term_apply, transport_apply]
    let env : Fin 2 → Encoded p := Fin.cases (baseEntry p fuel x) (Fin.cases (iteratorEntry p fuel h) Fin.elim0)
    have he : EncodedRoleEnv churchRoles env fuel h x :=
      fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i
    have htag : ∀ i : Fin 2, (env i).tag = none :=
      fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i
    let w : Fin p.worlds := ⟨0, hp⟩
    have frame : Frame env 1 fuel fuel w [] := Frame.start le_rfl
      (by dsimp [p]; omega) le_rfl
      (fun i => Fin.cases (Nat.le_succ _) (fun j => Fin.cases (Nat.le_succ _) (fun k => Fin.elim0 k) j) i)
      (fun i => Fin.cases (Nat.zero_le _) (fun j => Fin.cases le_rfl (fun k => Fin.elim0 k) j) i)
      (fun i _ label hi _ => by rw [htag] at hi; cases hi)
      (fun i j hi => by rw [htag] at hi; cases hi)
    have hl := roundTree_lower fuel body churchRoles [] env fuel w frame h x he le_rfl
    have heq : (fun i => (env i).value) =
        Fin.cases (app s x) (Fin.cases (liftedIterator r s h) Fin.elim0) := by
      funext i
      exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i
    simp only [List.length_nil, List.drop_zero, heq] at hl
    rw [church_body] at hl
    rw [retract_apply]
    -- State the folded form so unification needs only one unfolding on each side.
    change (finiteTree b).value h x ≤ observe fuel none (app (app f (liftedIterator r s h)) (app s x))
    exact hl.trans (observe_lower fuel none (app (app f (liftedIterator r s h)) (app s x)) w)

theorem treeOutputCover : TreeOutputCover :=
  treeOutputCover_iff_finite.mpr (fun b => by rw [raw_finiteTree]; exact treeCover_of_tree _)

theorem raw_isClosure : TypeConstruction.IsClosure raw :=
  (church_closure_and_data_iff_outputCover.mpr treeOutputCover).1

theorem raw_fixed_iff_treeCover (f : Behavior) : app raw f = f ↔ TreeCover f := by
  refine ⟨fun hf => hf ▸ treeOutputCover f, raw_fixes_of_treeCover⟩

theorem raw_fixed_iff_top_or_treeCover (f : Behavior) :
    app raw f = f ↔ f = ⊤ ∨ TreeCover f :=
  ⟨fun hf => Or.inr ((raw_fixed_iff_treeCover f).mp hf), raw_fixes_of_top_or_treeCover⟩

theorem typedOutputCover : Hereditary.TypedOutputCover typeCode := by
  intro f c hc
  obtain ⟨t, ht, ho⟩ := treeOutputCover f c hc
  exact ⟨t.term, t.term_typed, ht, ho⟩

private theorem treeJoin_has_tree (ts : List Tree) :
    ∃ t : Tree, treeJoin ts = t.term.denote Fin.elim0 := by
  induction ts with
  | nil =>
    refine ⟨.bot, ?_⟩
    apply ext
    intro h
    apply ext
    intro x
    rw [treeJoin, bot_apply, bot_apply, Tree.term_apply]
    exact (Tree.value_bot h x).symm
  | cons t ts ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨.join t u, ?_⟩
    rw [treeJoin, hu]
    apply ext
    intro h
    apply ext
    intro x
    rw [sup_app, sup_app, Tree.term_apply, Tree.term_apply, Tree.term_apply]
    rfl

/-- P4 in the paper's finite-join formulation. Trees can also contain
joins inside successor nodes. -/
theorem raw_fixed_iff_top_or_finite_joins (f : Behavior) :
    app raw f = f ↔ f = ⊤ ∨ ∀ c : Observation.Context, c.act f ≠ ⊥ →
      ∃ ts : List Tree, treeJoin ts ≤ f ∧ c.act (treeJoin ts) ≠ ⊥ := by
  rw [raw_fixed_iff_top_or_treeCover]
  apply or_congr Iff.rfl
  constructor
  · intro h c hc
    obtain ⟨t, ht, ho⟩ := h c hc
    exact ⟨[t], by simpa only [treeJoin, sup_bot_eq] using ht,
      by simpa only [treeJoin, sup_bot_eq] using ho⟩
  · intro h c hc
    obtain ⟨ts, hle, ho⟩ := h c hc
    obtain ⟨t, ht⟩ := treeJoin_has_tree ts
    exact ⟨t, ht ▸ hle, ht ▸ ho⟩

end Hstar.ChurchNumeral
