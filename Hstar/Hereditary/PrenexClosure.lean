module

public import Hstar.Hereditary.Prenex
public import Hstar.Hereditary.PrenexSpines
import Hstar.Hereditary.PrenexComparison

/-!
# Every prenex hereditary cast is a closure

For a simple type over atoms `Fin n`, one tagged assignment attains the
prenex cast on each finite Böhm source. Each atom receives the ranked
forwarding pair composed with its own Scott tag, so distinct atoms reject
each other's sections. The comparison with an arbitrary admissible
assignment follows the one-atom proof in `Closure`, with the expected
result atom carried through the induction. Finite attainment gives
closure by `prenexRaw_isClosure_of_attains`.
-/

@[expose] public section

namespace Hstar.Hereditary

open Observation (Behavior)
open Observation.Behavior
open Forwarding
open Tagged

namespace Tagged

variable {n : Nat}

private theorem compare_finite (fuel : Nat) {p : Layout} {m : Nat}
    (b : Bohm m) (env : Fin m → Behavior) (enc : Fin m → Encoded p)
    (sec : Fin n → Behavior) (k : Fin n) (limit rank : Nat) (w : Fin p.worlds)
    (pending : List (Fin m))
    (frame : Frame enc limit fuel rank w pending)
    (henv : RelatedEnv sec limit rank env enc) (hw : b.weight ≤ fuel)
    (types : List (ProbeType (Fin n))) (xs ys : List Behavior)
    (hargs : RelatedArgs sec types xs ys) (htypes : ∀ t ∈ types, typeSize t ≤ limit)
    (hlen : types.length ≤ limit) (hp : pending = [] ∨ types = []) :
    TagBound sec k (pending.map env)
      (applyList (b.denote env) xs)
      (applyList (applyList (b.denote (fun i => (enc i).value))
        (List.zipWith (sProbe p rank) types ys))
        ((probeStack rank w none).drop pending.length)) := by
  induction fuel generalizing m w k types xs ys with
  | zero => have := b.weight_pos; omega
  | succ fuel ih =>
    cases b with
    | bot => rw [Bohm.denote_bot, applyList_bot]; exact Or.inl _root_.bot_le
    | top => simp only [Bohm.denote_top, applyList_top]; exact TagBound.top
    | join a b =>
      rw [Bohm.denote_join, Bohm.denote_join, applyList_sup, applyList_sup, applyList_sup]
      change a.weight + b.weight + 1 ≤ fuel + 1 at hw
      exact (ih a env enc k w pending (frame.smaller (Nat.le_succ _)) henv (by omega)
        types xs ys hargs htypes hlen hp).join
        (ih b env enc k w pending (frame.smaller (Nat.le_succ _)) henv (by omega)
          types xs ys hargs htypes hlen hp)
    | lam b =>
      have hb : b.weight ≤ fuel := by change b.weight + 1 ≤ fuel + 1 at hw; omega
      cases hargs with
      | nil =>
        simp only [List.zipWith_nil_left, applyList]
        rw [frame.probe_cons none, applyList, Bohm.denote_lam_apply]
        apply TagBound.abstract
        intro u
        rw [Bohm.denote_lam_apply, ← eta_values_extend env u pending]
        have he : (fun i => (frame.nextEnv i).value) =
            Fin.cases (frame.nextEnv 0).value (fun i => (enc i).value) := by
          funext i
          exact Fin.cases rfl (fun _ => rfl) i
        have h := ih b (Fin.cases u env) frame.nextEnv k w (pending.map Fin.succ ++ [0])
          frame.bind (henv.enter_marker frame u) hb [] [] [] .nil (by simp) (by simp) (Or.inr rfl)
        simpa only [List.zipWith_nil_left, applyList, he] using h
      | @cons a as u v xs ys huv htail =>
        have he : pending = [] := hp.resolve_right (by simp)
        subst pending
        simp only [List.zipWith_cons_cons, applyList, Bohm.denote_lam_apply]
        have ha := htypes a (by simp)
        let enc' : Fin (m + 1) → Encoded p := Fin.cases (typedEntry p rank a v) enc
        have he : (fun i => (enc' i).value) =
            Fin.cases (sProbe p rank a v) (fun i => (enc i).value) := by
          funext i
          exact Fin.cases rfl (fun _ => rfl) i
        have h := ih b (Fin.cases u env) enc' k w [] (frame_enter_typed frame a v ha)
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
        apply TagBound.abstract
        intro u
        rw [Bohm.denote_kon_apply, ← eta_values_extend env u pending]
        have h := ih (b.rename Fin.succ) (Fin.cases u env) frame.nextEnv k w
          (pending.map Fin.succ ++ [0]) frame.bind (henv.enter_marker frame u)
          (by rwa [Bohm.weight_rename]) [] [] [] .nil (by simp) (by simp) (Or.inr rfl)
        simpa only [List.zipWith_nil_left, applyList, Bohm.denote_rename, Frame.nextEnv,
          Fin.cases_succ] using h
      | @cons a as u v xs ys huv htail =>
        have he : pending = [] := hp.resolve_right (by simp)
        subst pending
        simp only [List.zipWith_cons_cons, applyList, Bohm.denote_kon_apply]
        exact ih b env enc k w [] (frame.smaller (Nat.le_succ _)) henv hb as xs ys htail
          (fun t ht => htypes t (List.mem_cons_of_mem _ ht))
          (by simp only [List.length_cons] at hlen; omega) (Or.inl rfl)
    | head i bs =>
      rw [Bohm.denote_head_values, Bohm.denote_head_values]
      have hb : bs.weight ≤ fuel := by change bs.weight + 1 ≤ fuel + 1 at hw; omega
      apply compare_head frame henv i bs hb types xs ys hargs htypes hlen hp
      intro a ha t ht
      apply (rel_iff_args sec t _ _).mpr
      intro us vs hrel
      rw [rProbe_args _ _ _ _ _ hrel.lengths.2]
      have haw : a.weight ≤ fuel := (bs.weight_le_of_mem a ha).trans hb
      have hpos := a.weight_pos
      obtain ⟨fresh, hf⟩ := frame.restart (g := fuel) (rank' := rank) (by omega)
        (Nat.le_succ _) ((Nat.le_succ _).trans frame.rank_le)
      have hh := ih a env enc t.resultAtom fresh [] hf henv haw (domains t) us vs hrel
        (fun d hd => (domain_size_lt hd).le.trans ht) ((domains_length_le t).trans ht)
        (Or.inl rfl)
      exact hh.mono_right (observe_lower rank none _ fresh)

def finiteLayout (t : ProbeType (Fin n)) (b : Bohm 0) : Layout :=
  ⟨b.weight + typeSize t, b.weight + 1⟩

theorem finiteLayout_worlds_pos (t : ProbeType (Fin n)) (b : Bohm 0) :
    0 < (finiteLayout t b).worlds := by
  simp [finiteLayout]

/-- The tagged probe assignment used on the finite source `b`. -/
def finiteAssign (t : ProbeType (Fin n)) (b : Bohm 0) : Fin n → PairData :=
  assign (finiteLayout t b) b.weight

theorem finiteAssign_admissible (t : ProbeType (Fin n)) (b : Bohm 0) (i : Fin n) :
    Algebra.Admissible (finiteAssign t b i).1 (finiteAssign t b i).2 :=
  assign_admissible (finiteLayout_worlds_pos t b) b.weight i

end Tagged

namespace Tagged

variable {n : Nat}

/-- The layout for finite sources of weight at most `W`. -/
def boundedLayout (t : ProbeType (Fin n)) (W : Nat) : Layout :=
  ⟨W + typeSize t, W + 1⟩

/-- The tagged probe assignment used on every finite source of weight at most `W`. -/
def boundedAssign (t : ProbeType (Fin n)) (W : Nat) : Fin n → PairData :=
  assign (boundedLayout t W) W

theorem boundedAssign_admissible (t : ProbeType (Fin n)) (W : Nat) (i : Fin n) :
    Algebra.Admissible (boundedAssign t W i).1 (boundedAssign t W i).2 :=
  assign_admissible (by simp [boundedLayout]) W i

/-- The bounded tagged pairs are exact. -/
theorem boundedAssign_cancel (t : ProbeType (Fin n)) (W : Nat) (i : Fin n) (x : Behavior) :
    app (boundedAssign t W i).1 (app (boundedAssign t W i).2 x) = x :=
  assign_cancel (by simp [boundedLayout]) W i x

end Tagged

/-- One tagged assignment attains the prenex cast on every finite Böhm
source of weight at most `W`. -/
theorem prenexRaw_bounded_eq_probe {n : Nat} (t : ProbeType (Fin n)) {W : Nat} (b : Bohm 0)
    (hb : b.weight ≤ W) :
    app (prenexRaw t) (b.denote Fin.elim0) =
      app (probePair (Tagged.boundedAssign t W) t).1 (b.denote Fin.elim0) := by
  let p := Tagged.boundedLayout t W
  let f := b.denote Fin.elim0
  have hworld : 0 < p.worlds := by simp [p, Tagged.boundedLayout]
  apply le_antisymm
  · apply (prenexRaw_head_le_iff t f _ []).mpr
    intro ρ hρ
    let sec : Fin n → Behavior := fun i => (ρ i).2
    have hrel : RelWith sec t f (Tagged.rProbe p W t f) := by
      apply (rel_iff_args sec t _ _).mpr
      intro xs ys hargs
      rw [Tagged.rProbe_args _ _ _ _ _ hargs.lengths.2]
      let w : Fin p.worlds := ⟨0, hworld⟩
      let enc : Fin 0 → Encoded p := Fin.elim0
      have hframe : Frame enc (typeSize t) W W w [] := Frame.start le_rfl
        (by simp [p, Tagged.boundedLayout]) le_rfl (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
        (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      have h := compare_finite W b Fin.elim0 enc sec t.resultAtom (typeSize t) W w [] hframe
        (fun i => Fin.elim0 i) hb (domains t) xs ys hargs
        (fun a ha => (domain_size_lt ha).le) (domains_length_le t) (Or.inl rfl)
      have he : (fun i : Fin 0 => (enc i).value) = (Fin.elim0 : Fin 0 → Behavior) :=
        funext (fun i => Fin.elim0 i)
      rw [he] at h
      exact h.mono_right (observe_lower W none _ w)
    exact (rel_probePair t ρ hρ).1 _ _ hrel
  · exact (prenexRaw_head_le_iff t f _ []).mp le_rfl _ (Tagged.boundedAssign_admissible t W)

/-- One tagged assignment attains the prenex cast on a finite Böhm source. -/
theorem prenexRaw_finite_eq_probe {n : Nat} (t : ProbeType (Fin n)) (b : Bohm 0) :
    app (prenexRaw t) (b.denote Fin.elim0) =
      app (probePair (Tagged.finiteAssign t b) t).1 (b.denote Fin.elim0) :=
  prenexRaw_bounded_eq_probe t b le_rfl

/-- T3.4, closure half: the prenex cast over any finite number of
independently bound atoms is a closure on all concrete behaviors. -/
theorem prenexRaw_isClosure {n : Nat} (t : ProbeType (Fin n)) :
    TypeConstruction.IsClosure (prenexRaw t) :=
  prenexRaw_isClosure_of_attains t (fun b =>
    ⟨Tagged.finiteAssign t b, Tagged.finiteAssign_admissible t b, prenexRaw_finite_eq_probe t b⟩)

theorem closure_prenexRaw {n : Nat} (t : ProbeType (Fin n)) :
    closure (prenexRaw t) = prenexRaw t :=
  prenexRaw_isClosure t

end Hstar.Hereditary
