module

import Hstar.BohmStrictness
import Hstar.CallbackObservations
public import Hstar.HereditaryTypedSpines
import Hstar.HereditaryHeadComparison
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.SetLike

/-!
# Every raw hereditary cast is a closure

On a finite normal source one ranked exact pair dominates all admissible
actions. The comparison uses the logical relation at the types of
arguments and follows the original finite Böhm tree. Composition of
actions then gives idempotence on finite sources. Contextual approximation
lifts idempotence to all concrete behaviors.
-/

@[expose] public section

namespace Hstar.Hereditary

open Observation (Behavior Context)
open Observation.Behavior
open Forwarding

private theorem compare_finite (fuel : Nat) {p : Layout} {m : Nat}
    (b : Bohm m) (env : Fin m → Behavior) (enc : Fin m → Encoded p)
    (s : Behavior) (limit rank : Nat) (w : Fin p.worlds) (pending : List (Fin m))
    (frame : Frame enc limit fuel rank w pending)
    (henv : RelatedEnv s limit rank env enc) (hw : b.weight ≤ fuel)
    (types : List TypeCode) (xs ys : List Behavior)
    (hargs : RelatedArgs s types xs ys) (htypes : ∀ t ∈ types, typeSize t ≤ limit)
    (hlen : types.length ≤ limit) (hp : pending = [] ∨ types = []) :
    AnswerBound s (pending.map env)
      (applyList (b.denote env) xs)
      (applyList (applyList (b.denote (fun i => (enc i).value))
        (List.zipWith (sProbe (p := p) rank) types ys)) ((probeStack rank w none).drop pending.length)) := by
  induction fuel generalizing m w types xs ys with
  | zero => have := b.weight_pos; omega
  | succ fuel ih =>
    cases b with
    | bot => rw [Bohm.denote_bot, applyList_bot]; exact Or.inl _root_.bot_le
    | top => simp only [Bohm.denote_top, applyList_top]; exact Or.inr rfl
    | join a b =>
      rw [Bohm.denote_join, Bohm.denote_join, applyList_sup, applyList_sup, applyList_sup]
      change a.weight + b.weight + 1 ≤ fuel + 1 at hw
      exact (ih a env enc w pending (frame.smaller (Nat.le_succ _)) henv (by omega)
        types xs ys hargs htypes hlen hp).join
        (ih b env enc w pending (frame.smaller (Nat.le_succ _)) henv (by omega)
          types xs ys hargs htypes hlen hp)
    | lam b =>
      have hb : b.weight ≤ fuel := by change b.weight + 1 ≤ fuel + 1 at hw; omega
      cases hargs with
      | nil =>
        simp only [List.zipWith_nil_left, applyList]
        rw [frame.probe_cons none, applyList, Bohm.denote_lam_apply]
        apply AnswerBound.abstract
        intro u
        rw [Bohm.denote_lam_apply, ← eta_values_extend env u pending]
        have he : (fun i => (frame.nextEnv i).value) =
            Fin.cases (frame.nextEnv 0).value (fun i => (enc i).value) := by
          funext i
          exact Fin.cases rfl (fun _ => rfl) i
        have h := ih b (Fin.cases u env) frame.nextEnv w (pending.map Fin.succ ++ [0])
          frame.bind (henv.enter_marker frame u) hb [] [] [] .nil (by simp) (by simp) (Or.inr rfl)
        simpa only [List.zipWith_nil_left, applyList, he] using h
      | @cons a as u v xs ys huv htail =>
        have he : pending = [] := hp.resolve_right (by simp)
        subst pending
        simp only [List.zipWith_cons_cons, applyList, Bohm.denote_lam_apply]
        have ha := htypes a (by simp)
        let enc' : Fin (m + 1) → Encoded p := Fin.cases (typedEntry p rank a v) enc
        have he : (fun i => (enc' i).value) =
            Fin.cases (sProbe (p := p) rank a v) (fun i => (enc i).value) := by
          funext i
          exact Fin.cases rfl (fun _ => rfl) i
        have h := ih b (Fin.cases u env) enc' w [] (frame.enter_typed a v ha)
          (henv.enter_typed ha huv) hb as xs ys htail
          (fun t ht => htypes t (List.mem_cons_of_mem _ ht))
          (by simp only [List.length_cons] at hlen; omega) (Or.inl rfl)
        rwa [he] at h
    | kon b =>
      have hb : b.weight ≤ fuel := by change b.weight + 1 ≤ fuel + 1 at hw; omega
      cases hargs with
      | nil =>
        simp only [List.zipWith_nil_left, applyList]
        rw [frame.probe_cons none, applyList, Bohm.denote_kon_apply]
        apply AnswerBound.abstract
        intro u
        rw [Bohm.denote_kon_apply, ← eta_values_extend env u pending]
        have h := ih (b.rename Fin.succ) (Fin.cases u env) frame.nextEnv w
          (pending.map Fin.succ ++ [0]) frame.bind (henv.enter_marker frame u)
          (by rwa [Bohm.weight_rename]) [] [] [] .nil (by simp) (by simp) (Or.inr rfl)
        simpa only [List.zipWith_nil_left, applyList, Bohm.denote_rename, Frame.nextEnv,
          Fin.cases_succ] using h
      | @cons a as u v xs ys huv htail =>
        have he : pending = [] := hp.resolve_right (by simp)
        subst pending
        simp only [List.zipWith_cons_cons, applyList, Bohm.denote_kon_apply]
        exact ih b env enc w [] (frame.smaller (Nat.le_succ _)) henv hb as xs ys htail
          (fun t ht => htypes t (List.mem_cons_of_mem _ ht))
          (by simp only [List.length_cons] at hlen; omega) (Or.inl rfl)
    | head i bs =>
      rw [Bohm.denote_head_values, Bohm.denote_head_values]
      have hb : bs.weight ≤ fuel := by change bs.weight + 1 ≤ fuel + 1 at hw; omega
      apply compare_head frame henv i bs hb types xs ys hargs htypes hlen hp
      intro a ha t ht
      apply (rel_iff_args s t _ _).mpr
      intro us vs hrel
      rw [rProbe_args _ _ _ _ hrel.lengths.2]
      have haw : a.weight ≤ fuel := (bs.weight_le_of_mem a ha).trans hb
      have hpos := a.weight_pos
      obtain ⟨fresh, hf⟩ := frame.restart (g := fuel) (rank' := rank) (by omega)
        (Nat.le_succ _) ((Nat.le_succ _).trans frame.rank_le)
      have hh := ih a env enc fresh [] hf henv haw (domains t) us vs hrel
        (fun d hd => (domain_size_lt hd).le.trans ht) ((domains_length_le t).trans ht) (Or.inl rfl)
      have hbound := hh.mono_right (observe_lower rank none _ fresh)
      exact hbound

def finiteLayout (t : TypeCode) (b : Bohm 0) : Layout :=
  ⟨b.weight + typeSize t, b.weight + 1⟩

/-- A single exact transport realizes the raw value on a finite Böhm source. -/
theorem raw_finite_eq_probe (t : TypeCode) (b : Bohm 0) :
    app (raw t) (b.denote Fin.elim0) = rProbe (p := finiteLayout t b) b.weight t (b.denote Fin.elim0) := by
  let p := finiteLayout t b
  let n := b.weight
  let f := b.denote Fin.elim0
  have hworld : 0 < p.worlds := by simp [p, finiteLayout]
  apply le_antisymm
  · apply (raw_head_le_iff t f _ []).mpr
    intro r s hadm
    have hrel : Rel s t f (rProbe (p := p) n t f) := by
      apply (rel_iff_args s t _ _).mpr
      intro xs ys hargs
      rw [rProbe_args _ _ _ _ hargs.lengths.2]
      let w : Fin p.worlds := ⟨0, hworld⟩
      let enc : Fin 0 → Encoded p := Fin.elim0
      have hframe : Frame enc (typeSize t) n n w [] := Frame.start le_rfl
        (by simp [n, p, finiteLayout]) le_rfl (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
        (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      have h := compare_finite n b Fin.elim0 enc s (typeSize t) n w [] hframe
        (fun i => Fin.elim0 i) le_rfl (domains t) xs ys hargs
        (fun a ha => (domain_size_lt ha).le) (domains_length_le t) (Or.inl rfl)
      have he : (fun i : Fin 0 => (enc i).value) = (Fin.elim0 : Fin 0 → Behavior) :=
        funext (fun i => Fin.elim0 i)
      rw [he] at h
      exact h.mono_right (observe_lower n none _ w)
    exact (rel_action t hadm).1 _ _ hrel
  · have hadm : Algebra.Admissible (retract (p := p) n) (sectionMap (p := p) n) :=
      (Algebra.admissible_iff _ _).mpr (fun x => (cancel hworld n x).le)
    exact transport_le_raw t hadm f

theorem raw_finite_idempotent (t : TypeCode) (b : Bohm 0) :
    app (raw t) (app (raw t) (b.denote Fin.elim0)) = app (raw t) (b.denote Fin.elim0) := by
  let p := finiteLayout t b
  let r := retract (p := p) b.weight
  let s := sectionMap (p := p) b.weight
  let f := b.denote Fin.elim0
  have hadm : Algebra.Admissible r s := (Algebra.admissible_iff _ _).mpr
    (fun x => (cancel (by simp [p, finiteLayout]) b.weight x).le)
  apply le_antisymm ?_ (raw_extensive t _)
  apply (raw_head_le_iff t (app (raw t) f) _ []).mpr
  intro u v huv
  change app (action t u v).1 (app (raw t) f) ≤ app (raw t) f
  conv_lhs => rw [raw_finite_eq_probe t b]
  change app (action t u v).1 (app (action t r s).1 f) ≤ app (raw t) f
  rw [← Observation.Behavior.comp_apply]
  have he := congrArg Prod.fst (action_comp t u v r s)
  change (action t (Algebra.comp u r) (Algebra.comp s v)).1 =
    Algebra.comp (action t u v).1 (action t r s).1 at he
  rw [← he]
  exact transport_le_raw t (Algebra.admissible_comp huv hadm) f

/-- P3, for every one-atom simple hereditary arrow code. -/
theorem raw_isClosure (t : TypeCode) : TypeConstruction.IsClosure (raw t) := by
  apply TypeConstruction.isClosure_of_extensive_idempotent (raw_extensive t)
  intro f
  apply le_antisymm ?_ (raw_extensive t _)
  apply le_of_context_ne_bot
  intro c hc
  obtain ⟨g, hg⟩ := c.represent
  obtain ⟨u, hu⟩ := exists_term g
  let d : Context := .appRight (.ofTerm u)
    (.appRight (.ofTerm (rawTerm t)) (.appRight (.ofTerm (rawTerm t)) .hole))
  have hd (x : Behavior) : d.act x = c.act (app (raw t) (app (raw t) x)) := by
    change app (ofCode (.ofTerm u))
      (app (ofCode (.ofTerm (rawTerm t))) (app (ofCode (.ofTerm (rawTerm t))) x)) = _
    rw [← denote_eq, ← denote_eq, hu, hg]
    rfl
  obtain ⟨b, hb, hobs⟩ := d.bohm_ne_bot (show d.act f ≠ ⊥ by rwa [hd])
  rw [hd, raw_finite_idempotent] at hobs
  intro hz
  exact hobs (((c.act_mono (app_mono le_rfl hb)).trans_eq hz).antisymm _root_.bot_le)

theorem closure_raw (t : TypeCode) : closure (raw t) = raw t := raw_isClosure t

end Hstar.Hereditary
