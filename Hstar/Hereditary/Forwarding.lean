module

public import Hstar.Hereditary.ProbeFrames
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.SetLike

/-! Every failed finite eta comparison is detected by the ranked probes. -/

@[expose] public section

namespace Hstar.Hereditary.Forwarding

open Observation (Behavior)
open Observation.Behavior

theorem _root_.Hstar.BohmArgs.test_length {m : Nat} (bs : BohmArgs m)
    (check : Bohm m → Fin m → Bool) (vs : List (Fin m)) (h : bs.test check vs = true) :
    bs.elems.length = vs.length := by
  cases bs with
  | nil => cases vs with | nil => rfl | cons _ _ => cases h
  | cons b bs =>
    cases vs with
    | nil => cases h
    | cons v vs =>
      exact congrArg Nat.succ (bs.test_length check vs (Bool.and_eq_true_iff.mp h).2)

theorem _root_.Hstar.BohmArgs.test_eta_sound {m : Nat} (bs : BohmArgs m)
    (fuel : Nat) (vs : List (Fin m)) (env : Fin m → Behavior)
    (h : bs.test (fun b i => etaCompare fuel b i []) vs = true) :
    List.Forall₂ (· ≤ ·) (bs.values env) (vs.map env) := by
  cases bs with
  | nil => cases vs with | nil => exact .nil | cons _ _ => cases h
  | cons b bs =>
    cases vs with
    | nil => cases h
    | cons v vs =>
      obtain ⟨hb, ht⟩ := Bool.and_eq_true_iff.mp h
      exact .cons (etaCompare_sound fuel b v [] hb env) (bs.test_eta_sound fuel vs env ht)

def AnswerBound (s : Behavior) (pending : List Behavior) (source dest : Behavior) : Prop :=
  source ≤ applyList (app s dest) pending ∨ dest = ⊤

theorem AnswerBound.join {s : Behavior} {pending : List Behavior} {a b c d : Behavior}
    (ha : AnswerBound s pending a c) (hb : AnswerBound s pending b d) :
    AnswerBound s pending (a ⊔ b) (c ⊔ d) := by
  rcases ha with ha | rfl
  · rcases hb with hb | rfl
    · exact Or.inl (sup_le (ha.trans (applyList_mono (app_mono le_rfl le_sup_left) _))
        (hb.trans (applyList_mono (app_mono le_rfl le_sup_right) _)))
    · exact Or.inr (sup_top_eq _)
  · exact Or.inr (top_sup_eq _)

theorem AnswerBound.abstract (s : Behavior) (pending : List Behavior) (source dest : Behavior)
    (h : ∀ y, AnswerBound s (pending ++ [y]) (app source y) dest) :
    AnswerBound s pending source dest := by
  by_cases he : dest = ⊤
  · exact Or.inr he
  · refine Or.inl (le_of_app_le (fun y => ?_))
    have hh := (h y).resolve_right he
    rwa [applyList_append] at hh

theorem AnswerBound.mono_right {s : Behavior} {pending : List Behavior} {x y z : Behavior}
    (h : AnswerBound s pending x y) (hyz : y ≤ z) : AnswerBound s pending x z := by
  rcases h with h | rfl
  · exact Or.inl (h.trans (applyList_mono (app_mono le_rfl hyz) _))
  · exact Or.inr (_root_.le_top.antisymm hyz)

theorem Frame.guard_error {p : Layout} {m : Nat} {env : Fin m → Encoded p}
    {limit fuel rank : Nat} {w : Fin p.worlds} {pending : List (Fin m)}
    (h : Frame env limit (fuel + 1) rank w pending) (bs : BohmArgs m)
    (hlen : bs.elems.length = pending.length)
    (hfail : bs.test (fun a j => etaCompare fuel a j []) pending = false)
    (fields : Fin p.width → Behavior)
    (hfields : (List.ofFn fields).reverse =
      bs.values (fun i => (env i).value) ++ (markers rank w).drop pending.length)
    (checkRank : Nat)
    (detect : ∀ a ∈ bs.elems, ∀ j : Fin m, (env j).tag ≠ none →
      etaCompare fuel a j [] = false →
      observe checkRank (env j).tag (a.denote (fun i => (env i).value)) = ⊤) :
    guardValue (guards p (checkRank + 1)) w fields = ⊤ := by
  obtain ⟨pre, post, is, js, child, j, hsplit, hvars, hpre, _, hchild⟩ :=
    bs.test_failed_argument _ pending hlen hfail
  have hp : pending[pre.length]? = some j := by
    rw [hvars, List.getElem?_append_right (by omega), ← hpre, Nat.sub_self]
    rfl
  obtain ⟨index, hindex, htag⟩ := h.pendingTag pre.length j hp
  let xs := bs.values (fun i => (env i).value)
  have hvalue : xs[index.rev.val]? = some (child.denote (fun k => (env k).value)) := by
    dsimp only [xs]
    rw [hindex, BohmArgs.values_elems, hsplit, List.map_append,
      List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]
    rfl
  have hfield : fields index = child.denote (fun k => (env k).value) := by
    simpa only [Fin.rev_rev] using aligned_field xs hfields index.rev _ hvalue
  have hd := detect child (by rw [hsplit]; simp) j (by rw [htag]; simp) hchild
  rw [htag, ← hfield] at hd
  change app (Algebra.denote (guards p (checkRank + 1) w index)) (fields index) = ⊤ at hd
  exact _root_.le_top.antisymm (hd.ge.trans (guardValue_ge _ _ _ _))

theorem Frame.reject_eta {p : Layout} (fuel : Nat) {m : Nat}
    (b : Bohm m) (v : Fin m) (pending : List (Fin m))
    (env : Fin m → Encoded p) (limit rank : Nat) (w : Fin p.worlds)
    (h : Frame env limit fuel rank w pending) (hv : (env v).tag ≠ none)
    (hb : b.weight ≤ fuel) (hf : etaCompare fuel b v pending = false) :
    applyList (b.denote (fun i => (env i).value))
      ((probeStack rank w (env v).tag).drop pending.length) = ⊤ := by
  induction fuel generalizing m rank w with
  | zero => have := b.weight_pos; omega
  | succ fuel ih =>
    cases b with
    | bot => cases hf
    | top => rw [Bohm.denote_top, applyList_top]
    | join a b =>
      rw [Bohm.denote_join, applyList_sup]
      change a.weight + b.weight + 1 ≤ fuel + 1 at hb
      rcases Bool.and_eq_false_iff.mp hf with ha | hb'
      · rw [ih a v pending env rank w (h.smaller (Nat.le_succ _)) hv (by omega) ha, top_sup_eq]
      · rw [ih b v pending env rank w (h.smaller (Nat.le_succ _)) hv (by omega) hb', sup_top_eq]
    | lam b =>
      rw [h.probe_cons (env v).tag, applyList, Bohm.denote_lam_apply]
      have hh := ih b v.succ (pending.map Fin.succ ++ [0]) h.nextEnv rank w
        h.bind hv (by change b.weight + 1 ≤ fuel + 1 at hb; omega) hf
      have he : (fun i => (h.nextEnv i).value) =
          Fin.cases (h.nextEnv 0).value (fun i => (env i).value) := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      rwa [he] at hh
    | kon b =>
      rw [h.probe_cons (env v).tag, applyList, Bohm.denote_kon_apply]
      have hh := ih (b.rename Fin.succ) v.succ (pending.map Fin.succ ++ [0])
        h.nextEnv rank w h.bind hv
        (by rw [Bohm.weight_rename]; change b.weight + 1 ≤ fuel + 1 at hb; omega) hf
      rwa [Bohm.denote_rename] at hh
    | head i bs =>
      rw [Bohm.denote_head_values]
      let xs := bs.values (fun j => (env j).value)
      have hl : xs.length = bs.elems.length := by simp only [xs, BohmArgs.values_elems, List.length_map]
      have hw : bs.weight + 1 ≤ fuel + 1 := hb
      have hbs := bs.length_le_weight
      have ha := h.envArity i
      have hs := h.width
      have hk : pending.length + (env i).arity ≤ p.width := by omega
      change applyList (applyList (env i).value xs)
        ((probeStack rank w (env v).tag).drop pending.length) = ⊤
      by_cases he : xs.length = pending.length + (env i).arity
      · obtain ⟨fields, hfields, hstack⟩ := (env i).aligned xs rank w (env v).tag pending.length hk he
        rw [hstack]
        by_cases hiv : i = v
        · subst i
          have hz := (env v).marker_arity hv
          have hlen : bs.elems.length = pending.length := by omega
          have hfail : bs.test (fun a j => etaCompare fuel a j []) pending = false := by
            simpa only [etaCompare, beq_self_eq_true, Bool.true_and] using hf
          have henvRank := h.envRank v
          let subrank := (env v).rank - 1
          have hrr : (env v).rank = subrank + 1 := by dsimp [subrank]; omega
          have hfields' : (List.ofFn fields).reverse = xs ++ (markers rank w).drop pending.length := by
            simpa only [hz, List.drop_zero] using hfields
          have hguard := h.guard_error bs hlen hfail fields hfields' subrank (by
            intro child hc j hj hchild
            have hchildWeight := bs.weight_le_of_mem child hc
            have hpos := child.weight_pos
            obtain ⟨u, hu⟩ := h.restart (g := fuel) (rank' := subrank) (by omega) (Nat.le_succ _)
              (by dsimp [subrank]; omega)
            have ho := ih child j [] env subrank u hu hj (by omega) hchild
            simp only [List.length_nil, List.drop_zero] at ho
            exact _root_.le_top.antisymm (ho.ge.trans (observe_lower _ _ _ u)))
          rw [hrr, hguard, sup_top_eq]
        · cases ht : (env v).tag with
          | none => exact False.elim (hv ht)
          | some tag =>
            have hd : (env i).tag ≠ some tag := fun hi => hiv (h.distinct i v tag hi ht)
            simp [answer, hd]
      · exact (env i).unaligned xs rank w (env v).tag pending.length hk (by omega) he

/-- A whole forwarding test can select a world fresh for all open variables. -/
theorem observe_failed_eta {p : Layout} (fuel : Nat) {m : Nat}
    (b : Bohm m) (v : Fin m) (env : Fin m → Encoded p) (limit rank : Nat)
    (hwidth : fuel + limit ≤ p.width) (hworlds : m + fuel ≤ p.worlds)
    (hrank : fuel ≤ rank) (he : ∀ i, fuel ≤ (env i).rank)
    (ha : ∀ i, (env i).arity ≤ limit) (hd : DistinctMarkers env)
    (hv : (env v).tag ≠ none) (hb : b.weight ≤ fuel) (hf : etaCompare fuel b v [] = false) :
    observe rank (env v).tag (b.denote (fun i => (env i).value)) = ⊤ := by
  have hpos := b.weight_pos
  obtain ⟨w, hw⟩ := exists_freshWorld env (by omega)
  have h := Frame.start hwidth hworlds hrank he ha hd hw
  have ho := h.reject_eta fuel b v [] env limit rank w hv hb hf
  simp only [List.length_nil, List.drop_zero] at ho
  exact _root_.le_top.antisymm (ho.ge.trans (observe_lower _ _ _ w))

end Hstar.Hereditary.Forwarding
