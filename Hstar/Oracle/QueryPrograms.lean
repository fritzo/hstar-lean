module

public import Hstar.Oracle.TablePrograms

/-! # Closure of program collections under query compilation

Substitution, padding, combination and quantification require only
application and the finite constants. Parameters may be non-finite.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.ClosedPrograms
open Shallow Generation
open Shallow.Basis (concrete)
open Power (Ctx Pred)

variable {M : Completion → Prop} (m : ClosedPrograms M)
include m

local macro "closed_apps " m:ident : tactic =>
  `(tactic| with_reducible
    repeat' first
      | assumption
      | apply ($m).finite
      | exact ($m).hd
      | exact ($m).tl
      | apply ($m).push
      | apply ($m).compose
      | apply ($m).ap)

theorem promote_mem (n : ℕ) {f : Completion} (hf : M f) :
    M (promote n f) := by
  induction n generalizing f with
  | zero =>
    rw [promote]
    simp only [probe, pair, Horn.curryConsumer]
    closed_apps m
  | succ n ih =>
    rw [promote]
    apply m.ap
    · unfold Horn.curryConsumer
      closed_apps m
    apply ih
    unfold uncurryAt
    closed_apps m

theorem both_mem {f g : Completion} (hf : M f) (hg : M g) :
    M (both f g) := by
  unfold both
  closed_apps m

theorem combine_mem (n : ℕ) (b : Bool) {f g : Completion} (hf : M f)
    (hg : M g) : M (combine n b f g) := by
  induction n using Nat.strong_induction_on generalizing b f g with
  | h n ih =>
    match n, b with
    | 0, _ => exact m.both_mem hf hg
    | 1, false =>
      rw [combine, bothOne]
      apply m.ap
      · unfold Horn.curryConsumer
        closed_apps m
      apply m.both_mem
      · unfold checkTag
        apply m.both_mem <;> closed_apps m
      unfold chooseBranch
      closed_apps m
    | n + 1, true | n + 2, false =>
      rw [combine]
      apply m.ap
      · unfold Horn.curryConsumer
        closed_apps m
      apply ih _ (by omega)
      all_goals unfold uncurryAt; closed_apps m

theorem pad_mem (k n : ℕ) {f : Completion} (hf : M f) :
    M (Query.pad k n f) := by
  induction k generalizing n f with
  | zero => exact hf
  | succ k ih => exact ih _ (m.promote_mem n hf)

theorem atRank_mem {p : Query} (level : ℕ) (hp : M p.body) :
    M (p.atRank level) := m.pad_mem _ _ hp

theorem meet_mem {p q : Query} (hp : M p.body) (hq : M q.body) :
    M (p.meet q).body :=
  m.combine_mem _ _ (m.atRank_mem _ hp) (m.atRank_mem _ hq)

theorem neg_mem {p : Query} (hp : M p.body) :
    M p.neg.body := m.compose (m.finite _) hp

theorem imp_mem {p q : Query} (hp : M p.body) (hq : M q.body) :
    M (p.imp q).body :=
  m.combine_mem _ _ (m.atRank_mem _ (m.neg_mem hp)) (m.atRank_mem _ hq)

theorem exclude_mem {p : Query} (hp : M p.body) :
    M p.exclude.body := by
  apply m.ap _ hp
  unfold Horn.curryConsumer
  closed_apps m

theorem pull_mem {p : Query} {f : Completion} (hp : M p.body) (hf : M f) :
    M (p.pull f).body := m.compose hp hf

theorem all_mem {p : Query} (hp : M p.body) :
    M p.all.body := by
  unfold Query.all
  apply m.exclude_mem
  apply m.pull_mem (m.neg_mem hp)
  closed_apps m

theorem over_mem {p : Query} {e : Completion} (hp : M p.body) (he : M e) :
    M (p.over e).body := by
  unfold Query.over
  apply m.exclude_mem
  apply m.meet_mem
  · simp only [Query.eq, Generation.guard, box]
    closed_apps m
  apply m.pull_mem (m.neg_mem hp)
  closed_apps m

variable {z s k : Completion} {Γ : Ctx}
local notation "L" => Enumerated.language z s (Splits.fold k)

variable (hz : M z) (hs : M s) (hk : M k)
include hz hs hk

theorem datumTerm_mem (a : Power.Term Γ .num) : M (transNum L a) :=
  m.datum hz hs hk (datumTerm (iterations z s k) a)

theorem lower_mem {Δ : Ctx} : (p : Pred Δ) → M (lower z s k p).body
  | .eq a b => by
    rw [lower]
    exact m.push (m.datumTerm_mem hz hs hk a) (m.datumTerm_mem hz hs hk b)
  | .mem a (.var i) => by
    rw [lower]
    exact m.push
      (m.ap (m.ap (m.finite _) (m.field (z := z) (s := s) (k := k) (fieldProj i)))
        (m.datumTerm_mem hz hs hk a))
      (m.finite _)
  | .mem a (.name p) => by
    rw [lower]
    exact m.pull_mem (lower_mem p) (m.push (m.datumTerm_mem hz hs hk a) (m.finite _))
  | .bot => by rw [lower]; exact m.push (m.finite _) (m.finite _)
  | .meet p q => by rw [lower]; exact m.meet_mem (lower_mem p) (lower_mem q)
  | .imp p q => by rw [lower]; exact m.imp_mem (lower_mem p) (lower_mem q)
  | .all .num p => by
    rw [lower]
    apply m.over_mem (lower_mem p)
    exact m.enumeration hz hs
  | .all .sets p => by rw [lower]; exact m.all_mem (lower_mem p)

end Hstar.Observation.Completion.Reflection.ClosedPrograms
