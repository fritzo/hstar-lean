module

public import Hstar.Oracle.OpenLift

/-! # Syntactic proofs by specialization and discharge alone -/

@[expose] public section
namespace Hstar.Observation.Completion.Cut.Ground
open OpenModel

/-- A ground claim abbreviates its constant function. The first step
specializes a seed and writes the result in reduced form. -/
inductive Compact : Term → Prop where
  | specialize (l : Label) (z : Term) :
      Compact ((rule free (free.hd z) (free.tl z) l).pack free)
  | discharge (a r : Term) : Compact (done free a) → Compact (need free a r) → Compact r

theorem consume {xs : List Term} {v : Term} (h : Compact (packet free xs v))
    (hs : ∀ x ∈ xs, Compact (done free x)) : Compact (done free v) := by
  induction xs with
  | nil => exact h
  | cons a xs ih =>
    exact ih (.discharge a _ (hs a (by simp)) h) (fun x hx => hs x (List.mem_cons_of_mem _ hx))

theorem compress {x : Term} (d : Proof x) : Compact (done free x) := by
  induction d with
  | fire l x y _ ih =>
    have h := Compact.specialize l (free.pair x y)
    rw [free.hd_pair, free.tl_pair] at h
    exact consume h ih

theorem free_separated : Library.Separated free := by
  constructor
  intro he
  exact distinct_tags.distinct (congrArg (eval frame) he)

theorem expand {x : Term} (d : Compact x) : Library.valid (m := free) Proof x := by
  induction d with
  | specialize l z => exact ⟨_,rfl,fun h => .fire l _ _ h⟩
  | discharge _ _ _ _ ha hr => exact Library.valid_discharge free_separated ha hr

theorem compact_iff (x : Term) : Compact (done free x) ↔ Proof x := by
  refine ⟨fun h => ?_,compress⟩
  exact (Library.valid_pack free_separated Proof ⟨[],x⟩).mp (expand h) (by simp)

theorem eval_packet (xs : List Term) (v : Term) :
    eval frame (packet free xs v) =
      packet frame (xs.map (eval frame)) (eval frame v) := by
  induction xs with
  | nil => exact (eval_pair _ _ _).trans (congrArg₂ frame.pair (eval_lit _ _) rfl)
  | cons a xs ih =>
    change eval frame (need free a (packet free xs v)) = _
    rw [need, eval_pair, eval_lit, eval_pair, ih]
    rfl

/-- Specializing the actual combinator agrees with the ground syntax. -/
theorem eval_specialize (l : Label) (z : Term) :
    eval frame ((rule free (free.hd z) (free.tl z) l).pack free) =
      app (library.seed l) (eval frame z) := by
  change _ = library.call (library.seed l) _
  rw [library.reduce, ← eval_hd, ← eval_tl, ← rule_map]
  exact eval_packet _ _

theorem Compact.replay {p : Completion → Prop} (h : library.Closed p)
    {x : Term} (d : Compact x) : p (library.const (eval frame x)) := by
  induction d with
  | specialize l z =>
    rw [eval_specialize]
    exact h.specialize _ _ (h.start l)
  | discharge a r _ _ ha hr =>
    rw [done, eval_pair, eval_lit] at ha
    rw [need, eval_pair, eval_pair, eval_lit] at hr
    exact h.discharge _ _ ha hr

end Hstar.Observation.Completion.Cut.Ground

namespace Hstar.Power
open Observation Completion Cut Ground

theorem compact_translation {p : Pred []} (d : Deriv .full p) :
    Compact (done free (statement p)) :=
  compress (ground_translation d)

theorem compact_sound (p : Pred []) (h : Compact (done free (statement p))) :
    Holds (Γ := []) (fun v => nomatch v) p :=
  ground_sound p ((compact_iff _).mp h)

end Hstar.Power
