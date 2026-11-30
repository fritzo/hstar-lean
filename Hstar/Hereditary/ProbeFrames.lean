module

public import Hstar.Hereditary.ProbeStacks
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Group.Nat.Defs

/-! Keep the original binder names distinct while probing under abstractions. -/

@[expose] public section

namespace Hstar.Hereditary.Forwarding

open Observation (Behavior)
open Observation.Behavior

def DistinctMarkers {p : Layout} {m : Nat} (env : Fin m → Encoded p) : Prop :=
  ∀ (i j : Fin m) (label : Fin p.worlds × Fin p.width),
    (env i).tag = some label → (env j).tag = some label → i = j

def FreshWorld {p : Layout} {m : Nat} (env : Fin m → Encoded p) (w : Fin p.worlds) : Prop :=
  ∀ i j, (env i).tag ≠ some (w, j)

theorem exists_freshWorld {p : Layout} {m : Nat} (env : Fin m → Encoded p)
    (h : m < p.worlds) : ∃ w, FreshWorld env w := by
  classical
  let worldOf : Fin m → Fin p.worlds := fun i =>
    ((env i).tag.map Prod.fst).getD ⟨0, by omega⟩
  let used := Finset.univ.image worldOf
  have hc : used.card ≤ m := Finset.card_image_le.trans_eq (by simp)
  obtain ⟨w, hw⟩ : ∃ w : Fin p.worlds, w ∉ used := by
    by_contra! hn
    have he : used = Finset.univ := Finset.eq_univ_of_forall hn
    rw [he, Finset.card_univ, Fintype.card_fin] at hc
    omega
  refine ⟨w, fun i j he => hw (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩)⟩
  simp [worldOf, he]

structure Frame {p : Layout} {m : Nat} (env : Fin m → Encoded p)
    (limit fuel rank : Nat) (world : Fin p.worlds) (pending : List (Fin m)) : Prop where
  width : pending.length + fuel + limit ≤ p.width
  worlds : m + fuel ≤ p.worlds
  rank_le : fuel ≤ rank
  envRank : ∀ i, fuel ≤ (env i).rank
  envArity : ∀ i, (env i).arity ≤ limit
  distinct : DistinctMarkers env
  used : ∀ i j, (env i).tag = some (world, j) → j.rev.val < pending.length
  pendingTag : ∀ j i, pending[j]? = some i →
    ∃ index : Fin p.width, index.rev.val = j ∧ (env i).tag = some (world, index)

theorem Frame.smaller {p : Layout} {m : Nat} {env : Fin m → Encoded p} {limit f g rank : Nat}
    {world : Fin p.worlds} {pending : List (Fin m)}
    (h : Frame env limit f rank world pending) (hgf : g ≤ f) :
    Frame env limit g rank world pending where
  width := by have := h.width; omega
  worlds := by have := h.worlds; omega
  rank_le := hgf.trans h.rank_le
  envRank i := hgf.trans (h.envRank i)
  envArity := h.envArity
  distinct := h.distinct
  used := h.used
  pendingTag := h.pendingTag

theorem Frame.start {p : Layout} {m : Nat} {env : Fin m → Encoded p} {limit fuel rank : Nat}
    (hwidth : fuel + limit ≤ p.width) (hworlds : m + fuel ≤ p.worlds) (hrank : fuel ≤ rank)
    (he : ∀ i, fuel ≤ (env i).rank) (ha : ∀ i, (env i).arity ≤ limit)
    (hd : DistinctMarkers env) {w : Fin p.worlds} (hf : FreshWorld env w) :
    Frame env limit fuel rank w [] where
  width := by simpa using hwidth
  worlds := hworlds
  rank_le := hrank
  envRank := he
  envArity := ha
  distinct := hd
  used i j hi := False.elim (hf i j hi)
  pendingTag _ _ h := by cases h

theorem Frame.restart {p : Layout} {m : Nat} {env : Fin m → Encoded p} {limit f g rank rank' : Nat}
    {world : Fin p.worlds} {pending : List (Fin m)}
    (h : Frame env limit f rank world pending) (hg : 0 < g) (hgf : g ≤ f) (hr : g ≤ rank') :
    ∃ w : Fin p.worlds, Frame env limit g rank' w [] := by
  obtain ⟨w, hw⟩ := exists_freshWorld env (by have := h.worlds; omega)
  exact ⟨w, Frame.start (by have := h.width; omega) (by have := h.worlds; omega)
    hr (fun i => hgf.trans (h.envRank i)) h.envArity h.distinct hw⟩

def Frame.nextIndex {p : Layout} {m : Nat} {env : Fin m → Encoded p} {limit fuel rank : Nat}
    {world : Fin p.worlds} {pending : List (Fin m)}
    (h : Frame env limit (fuel + 1) rank world pending) : Fin p.width :=
  ⟨pending.length, by have := h.width; omega⟩

def Frame.nextEnv {p : Layout} {m : Nat} {env : Fin m → Encoded p} {limit fuel rank : Nat}
    {world : Fin p.worlds} {pending : List (Fin m)}
    (h : Frame env limit (fuel + 1) rank world pending) : Fin (m + 1) → Encoded p :=
  Fin.cases (markerEntry p rank world h.nextIndex.rev) env

theorem Frame.bind {p : Layout} {m : Nat} {env : Fin m → Encoded p} {limit fuel rank : Nat}
    {world : Fin p.worlds} {pending : List (Fin m)}
    (h : Frame env limit (fuel + 1) rank world pending) :
    Frame h.nextEnv limit fuel rank world (pending.map Fin.succ ++ [0]) := by
  have hi : h.nextIndex.val = pending.length := rfl
  have hnew (i : Fin m) : (env i).tag ≠ some (world, h.nextIndex.rev) := by
    intro he
    have hh := h.used i _ he
    rw [Fin.rev_rev, hi] at hh
    exact (lt_irrefl _ hh)
  refine ⟨?_, ?_, (Nat.le_succ _).trans h.rank_le, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_map, List.length_singleton]
    have := h.width
    omega
  · have := h.worlds
    omega
  · intro i
    exact Fin.cases ((Nat.le_succ _).trans h.rank_le) (fun j => (Nat.le_succ _).trans (h.envRank j)) i
  · intro i
    exact Fin.cases (Nat.zero_le _) h.envArity i
  · intro i j label
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · intro _ _; rfl
    · intro ha hb
      change some (world, h.nextIndex.rev) = some label at ha
      exact False.elim (hnew j (hb.trans ha.symm))
    · intro ha hb
      change some (world, h.nextIndex.rev) = some label at hb
      exact False.elim (hnew i (ha.trans hb.symm))
    · intro ha hb
      exact congrArg Fin.succ (h.distinct i j label ha hb)
  · intro i j
    refine Fin.cases ?_ (fun i hi => ?_) i
    · intro hj
      change some (world, h.nextIndex.rev) = some (world, j) at hj
      have he : h.nextIndex.rev = j := congrArg Prod.snd (Option.some.inj hj)
      rw [← he, Fin.rev_rev, hi]
      simp
    · have hb := h.used i j hi
      simp only [List.length_append, List.length_map, List.length_singleton]
      omega
  · intro j i hj
    by_cases hp : j < pending.length
    · rw [List.getElem?_append_left (by simpa using hp), List.getElem?_map] at hj
      cases he : pending[j]? with
      | none => simp [he] at hj
      | some v =>
        simp only [he, Option.map_some, Option.some.injEq] at hj
        subst i
        exact h.pendingTag j v he
    · have hjl := (List.getElem?_eq_some_iff.mp hj).choose
      simp only [List.length_append, List.length_map, List.length_singleton] at hjl
      have he : j = pending.length := by omega
      subst j
      rw [List.getElem?_append_right (by simp), List.length_map, Nat.sub_self] at hj
      have hzero : i = 0 := (Option.some.inj hj).symm
      subst i
      exact ⟨h.nextIndex.rev, by rw [Fin.rev_rev, hi], rfl⟩

theorem Frame.probe_cons {p : Layout} {m : Nat} {env : Fin m → Encoded p}
    {limit fuel rank : Nat} {w : Fin p.worlds} {pending : List (Fin m)}
    (h : Frame env limit (fuel + 1) rank w pending) (target : p.Label) :
    (probeStack rank w target).drop pending.length =
      (h.nextEnv 0).value :: (probeStack rank w target).drop (pending.map Fin.succ ++ [0]).length := by
  have hm := probe_getElem? rank w target h.nextIndex
  change (probeStack rank w target)[pending.length]? = some ((h.nextEnv 0).value) at hm
  obtain ⟨hb, he⟩ := List.getElem?_eq_some_iff.mp hm
  rw [List.drop_eq_getElem_cons hb, he]
  simp

end Hstar.Hereditary.Forwarding
