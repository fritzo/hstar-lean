module

public import Hstar.Hereditary.PrenexSpines

/-!
# Comparing a finite normal head against the tagged pairs

This follows `HeadComparison` with one change. A typed variable answers
with its payload tagged by its own result atom, and the comparison projects
the answer at the expected atom. Equal atoms reduce to the one-atom
comparison. Distinct atoms project to TOP.
-/

@[expose] public section

namespace Hstar.Hereditary.Tagged

open Observation (Behavior)
open Observation.Behavior

local notation "TOP" => (Top.top : Behavior)
open Forwarding

variable {n : Nat}

def RelatedEnv {p : Layout} {m : Nat} (sec : Fin n → Behavior) (limit rank : Nat)
    (env : Fin m → Behavior) (encoded : Fin m → Encoded p) : Prop :=
  ∀ i, (encoded i).tag ≠ none ∨ ∃ (t : ProbeType (Fin n)) (y : Behavior),
    encoded i = typedEntry p rank t y ∧ typeSize t ≤ limit ∧ RelWith sec t (env i) y

theorem RelatedEnv.enter_typed {p : Layout} {m : Nat} {sec : Fin n → Behavior} {limit rank : Nat}
    {env : Fin m → Behavior} {enc : Fin m → Encoded p}
    (he : RelatedEnv sec limit rank env enc) {t : ProbeType (Fin n)} {u v : Behavior}
    (ht : typeSize t ≤ limit) (huv : RelWith sec t u v) :
    RelatedEnv sec limit rank (Fin.cases u env) (Fin.cases (typedEntry p rank t v) enc) :=
  fun i => Fin.cases (Or.inr ⟨t, v, rfl, ht, huv⟩) he i

theorem RelatedEnv.enter_marker {p : Layout} {m : Nat} {sec : Fin n → Behavior}
    {limit rank fuel : Nat}
    {env : Fin m → Behavior} {enc : Fin m → Encoded p} {w : Fin p.worlds}
    {pending : List (Fin m)} (he : RelatedEnv sec limit rank env enc)
    (h : Frame enc limit (fuel + 1) rank w pending) (u : Behavior) :
    RelatedEnv sec limit rank (Fin.cases u env) h.nextEnv :=
  fun i => Fin.cases (Or.inl (by simp [Frame.nextEnv, markerEntry])) he i

theorem frame_enter_typed {p : Layout} {m : Nat} {limit rank fuel : Nat}
    {enc : Fin m → Encoded p} {w : Fin p.worlds}
    (h : Frame enc limit (fuel + 1) rank w [])
    (t : ProbeType (Fin n)) (v : Behavior) (ht : typeSize t ≤ limit) :
    Frame (Fin.cases (typedEntry p rank t v) enc) limit fuel rank w [] := by
  apply Frame.start (by have := h.width; simp only [List.length_nil, Nat.zero_add] at this; omega)
    (by have := h.worlds; omega) ((Nat.le_succ _).trans h.rank_le)
  · intro i
    exact Fin.cases (Nat.le_trans (Nat.le_succ _) h.rank_le |>.trans (Nat.le_succ _))
      (fun j => (Nat.le_succ _).trans (h.envRank j)) i
  · intro i
    exact Fin.cases ((domains_length_le t).trans ht) h.envArity i
  · intro i j label
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · intro _ _; rfl
    · intro h _; cases h
    · intro _ h; cases h
    · intro hi hj; exact congrArg Fin.succ (h.distinct i j label hi hj)
  · intro i j
    refine Fin.cases ?_ (fun i hi => ?_) i
    · intro h; cases h
    · have := h.used i j hi
      simp at this

private theorem related_prefix {p : Layout} {sec : Fin n → Behavior} {m : Nat}
    {src : List (ProbeType (Fin n))}
    {xs ys : List Behavior} (hargs : RelatedArgs sec src xs ys) (orig : List (Bohm m))
    (left right : Fin m → Behavior) (dst : List (ProbeType (Fin n))) (rank : Nat)
    (hlen : dst.length ≤ orig.length + src.length)
    (hchildren : ∀ b ∈ orig, ∀ t ∈ dst,
      RelWith sec t (b.denote left) (rProbe p rank t (b.denote right)))
    (hchange : ∀ a ∈ src, ∀ b ∈ dst, ∀ x y, RelWith sec a x y →
      RelWith sec b x (rProbe p rank b (sProbe p rank a y))) :
    RelatedArgs sec dst ((orig.map (Bohm.denote left) ++ xs).take dst.length)
      (List.zipWith (rProbe p rank) dst
        (orig.map (Bohm.denote right) ++ List.zipWith (sProbe p rank) src ys)) := by
  induction orig generalizing dst with
  | nil =>
    simp only [List.map_nil, List.nil_append] at *
    exact hargs.map_prefix dst (by simpa using hlen) _ _ hchange
  | cons a orig ih =>
    cases dst with
    | nil => exact .nil
    | cons d ds =>
      refine .cons (hchildren a (by simp) d (by simp)) (ih ds ?_ ?_ ?_)
      · simp only [List.length_cons] at hlen
        omega
      · exact fun b hb t ht => hchildren b (List.mem_cons_of_mem _ hb) t (List.mem_cons_of_mem _ ht)
      · exact fun b hb t ht => hchange b hb t (List.mem_cons_of_mem _ ht)

private theorem zipWith_take_right {α β γ : Type} (f : α → β → γ) (as : List α) (bs : List β) :
    List.zipWith f as (bs.take as.length) = List.zipWith f as bs := by
  induction as generalizing bs with
  | nil => rfl
  | cons a as ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      change f a b :: List.zipWith f as (bs.take as.length) = _
      rw [ih]
      rfl

private theorem aligned_drop {α β : Type} (f : α → β) (orig : List α) (xs : List β) (arity k : Nat)
    (h : orig.length + xs.length = k + arity) (hp : k = 0 ∨ xs = []) :
    (orig.map f ++ xs).drop arity = (orig.drop arity).map f := by
  rcases hp with rfl | rfl
  · have h₁ : (orig.map f ++ xs).drop arity = [] := by
      apply List.drop_eq_nil_iff.mpr
      simpa using h.le
    have h₂ : orig.drop arity = [] := List.drop_eq_nil_iff.mpr (by omega)
    rw [h₁, h₂, List.map_nil]
  · simp

/-- At a head the clock checks arity, the rank guards check synthetic
answer arguments, the typed prefix is compared at its own types, and the
answer tag is compared with the expected atom `k`. -/
theorem compare_head {p : Layout} {m : Nat} {env : Fin m → Behavior} {enc : Fin m → Encoded p}
    {sec : Fin n → Behavior} {k : Fin n} {limit rank fuel : Nat} {w : Fin p.worlds}
    {pending : List (Fin m)}
    (frame : Frame enc limit (fuel + 1) rank w pending)
    (henv : RelatedEnv sec limit rank env enc) (i : Fin m) (bs : BohmArgs m)
    (hw : bs.weight ≤ fuel)
    (types : List (ProbeType (Fin n))) (xs ys : List Behavior)
    (hargs : RelatedArgs sec types xs ys)
    (htypes : ∀ t ∈ types, typeSize t ≤ limit) (hlen : types.length ≤ limit)
    (hp : pending = [] ∨ types = [])
    (hchildren : ∀ b ∈ bs.elems, ∀ t : ProbeType (Fin n), typeSize t ≤ limit →
      RelWith sec t (b.denote env) (rProbe p rank t (b.denote (fun i => (enc i).value)))) :
    TagBound sec k (pending.map env)
      (applyList (applyList (env i) (bs.values env)) xs)
      (applyList (applyList (applyList (enc i).value (bs.values (fun i => (enc i).value)))
        (List.zipWith (sProbe p rank) types ys)) ((probeStack rank w none).drop pending.length)) := by
  let orig := bs.elems
  let ys' := List.zipWith (sProbe p rank) types ys
  let right := fun j : Fin m => (enc j).value
  let leftArgs := orig.map (Bohm.denote env) ++ xs
  let rightArgs := orig.map (Bohm.denote right) ++ ys'
  have hys' : ys'.length = types.length := by simp [ys', hargs.lengths.2]
  have hrightLen : rightArgs.length = orig.length + types.length := by simp [rightArgs, hys']
  have hw' := frame.width
  have hbs : orig.length ≤ fuel := bs.length_le_weight.trans hw
  have hari := frame.envArity i
  have hkw : pending.length + (enc i).arity ≤ p.width := by omega
  rw [BohmArgs.values_elems, BohmArgs.values_elems,
    ← applyList_append (env i) _ xs, ← applyList_append (enc i).value _ ys']
  change TagBound sec k (pending.map env) (applyList (env i) leftArgs)
    (applyList (applyList (enc i).value rightArgs) ((probeStack rank w none).drop pending.length))
  by_cases hlen' : rightArgs.length = pending.length + (enc i).arity
  · obtain ⟨fields, hfields, heval⟩ := (enc i).aligned rightArgs rank w none pending.length hkw hlen'
    rw [heval]
    rcases henv i with hbad | ⟨t, y, hentry, hsize, hrel⟩
    · have ht : answer none (enc i).tag ((enc i).payload (rightArgs.take (enc i).arity)) = TOP := by
        simp [answer, hbad]
      rw [ht, top_sup_eq]
      exact TagBound.top
    · let ar := (domains t).length
      have har : (enc i).arity = ar := congrArg Encoded.arity hentry
      have hright : rightArgs.length = pending.length + ar :=
        hlen'.trans (congrArg (pending.length + ·) har)
      have hl : orig.length + types.length = pending.length + ar := hrightLen.symm.trans hright
      let rest := BohmArgs.ofList (orig.drop ar)
      have leftDrop : leftArgs.drop ar = rest.values env := by
        rw [Polynomial.args_values_ofList]
        exact aligned_drop _ _ _ _ _ (by rw [hargs.lengths.1]; exact hl)
          (by
            rcases hp with h | h
            · exact Or.inl (by simp [h])
            · exact Or.inr (List.length_eq_zero_iff.mp (by rw [hargs.lengths.1, h]; rfl)))
      have rightDrop : rightArgs.drop ar = rest.values right := by
        rw [Polynomial.args_values_ofList]
        exact aligned_drop _ _ _ _ _ (by rw [hys']; exact hl)
          (by
            rcases hp with h | h
            · exact Or.inl (by simp [h])
            · exact Or.inr (List.length_eq_zero_iff.mp (by rw [hys', h]; rfl)))
      have hrest : rest.elems = orig.drop ar := by
        dsimp [rest]
        induction orig.drop ar with
        | nil => rfl
        | cons a xs ih => exact congrArg (List.cons a) ih
      have hrestLen : rest.elems.length = pending.length := by
        have hh := congrArg List.length rightDrop
        rw [List.length_drop, hright, BohmArgs.values_elems, List.length_map] at hh
        omega
      have hwMem (b : Bohm m) (h : b ∈ rest.elems) : b.weight ≤ fuel := by
        rw [hrest] at h
        exact (bs.weight_le_of_mem b (List.mem_of_mem_drop h)).trans hw
      rw [har, rightDrop] at hfields
      rw [hentry]
      change TagBound sec k (pending.map env) (applyList (env i) leftArgs)
        (inj t.resultAtom (applyList y (List.zipWith (rProbe p rank) (domains t) (rightArgs.take ar))) ⊔
          guardValue (guards p (rank + 1)) w fields)
      cases ht : rest.test (fun b j => etaCompare fuel b j []) pending with
      | false =>
        have htop := frame.guard_error rest hrestLen ht fields hfields rank (by
          intro child hm j hj hf
          exact observe_failed_eta fuel child j enc limit rank (by omega)
            (by have := frame.worlds; omega) ((Nat.le_succ _).trans frame.rank_le)
            (fun j => (Nat.le_succ _).trans (frame.envRank j)) frame.envArity
            frame.distinct hj (hwMem child hm) hf)
        rw [htop, sup_top_eq]
        exact TagBound.top
      | true =>
        have htyped := related_prefix (p := p) hargs orig env right (domains t) rank (by omega)
          (fun b hb d hd => hchildren b hb d ((domain_size_lt hd).le.trans hsize))
          (fun a ha b hb u v huv => rel_probe_variable rank limit w (by omega) sec a b u v
            (htypes a ha) ((domain_size_lt hb).le.trans hsize) huv)
        rw [← zipWith_take_right _ (domains t) rightArgs] at htyped
        have hr := (rel_iff_args sec t _ _).mp hrel _ _ htyped
        refine TagBound.of_rel hr ?_ le_sup_left
        conv_lhs => rw [← List.take_append_drop ar leftArgs, applyList_append, leftDrop]
        exact applyList_mono₂ le_rfl (rest.test_eta_sound fuel pending env ht)
  · rw [(enc i).unaligned rightArgs rank w none pending.length hkw (by omega) hlen']
    exact TagBound.top

end Hstar.Hereditary.Tagged
