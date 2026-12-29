module

public import Hstar.Oracle.ReflectionLevels
public import Hstar.Oracle.SelectorGuard
import Hstar.Oracle.CompletedOrder

/-! # Compiling logical operations to a program and an external level

Promotion keeps the two sides of a connective at a common level.
Restriction to an enumerated domain uses a selector in the challenge.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
open Shallow.Basis (concrete push_at hd_pair tl_pair)
open Generation
local notation "K" => embed (Algebra.denote Term.k)
local notation "C" => embed (Algebra.denote Term.c)

structure Query where
  rank : ℕ
  body : Completion

namespace Query

def Accepts (p : Query) (x : Completion) := Holds p.rank (app p.body x)

def pad : ℕ → ℕ → Completion → Completion
  | 0, _, e => e
  | k + 1, n, e => pad k (n + 1) (promote n e)

theorem pad_at (k n : ℕ) (e x : Completion) :
    Holds (n + k) (app (pad k n e) x) ↔ Holds n (app e x) := by
  induction k generalizing n e with
  | zero => rfl
  | succ k ih => rw [pad, show n + (k+1) = n+1+k by omega, ih, promote_at]

def atRank (p : Query) (m : ℕ) := pad (m - p.rank) p.rank p.body

theorem atRank_iff (p : Query) {m : ℕ} (h : p.rank ≤ m) (x : Completion) :
    Holds m (app (p.atRank m) x) ↔ p.Accepts x := by
  have e := pad_at (m - p.rank) p.rank p.body x
  rw [Nat.add_sub_of_le h] at e
  exact e

def eq (f g : Completion) : Query := ⟨0, concrete.push f g⟩

theorem eq_at (f g x : Completion) : (eq f g).Accepts x ↔ app f x = app g x := by
  simp only [eq, Accepts, Holds, push_at, hd_pair, tl_pair]

def pull (p : Query) (f : Completion) : Query := ⟨p.rank, comp p.body f⟩

theorem pull_at (p : Query) (f x : Completion) : (p.pull f).Accepts x ↔ p.Accepts (app f x) := by
  simp only [pull, Accepts, comp_apply]

def neg (p : Query) : Query := ⟨p.rank + 1, comp K p.body⟩

theorem neg_at (p : Query) (x : Completion) : p.neg.Accepts x ↔ ¬ p.Accepts x := by
  simp only [neg, Accepts, holds_step, comp_apply, k_apply, forall_const]

def meet (p q : Query) : Query :=
  let m := max p.rank q.rank
  ⟨m, combine m false (p.atRank m) (q.atRank m)⟩

theorem meet_at (p q : Query) (x : Completion) :
    (p.meet q).Accepts x ↔ p.Accepts x ∧ q.Accepts x := by
  simp only [meet, Accepts, combine_and, atRank_iff _ (le_max_left _ _),
    atRank_iff _ (le_max_right _ _)]

def imp (p q : Query) : Query :=
  let m := max p.rank (q.rank - 1) + 1
  ⟨m, combine m true (p.neg.atRank m) (q.atRank m)⟩

theorem imp_at (p q : Query) (x : Completion) :
    (p.imp q).Accepts x ↔ (p.Accepts x → q.Accepts x) := by
  let m := max p.rank (q.rank - 1) + 1
  have hp : p.neg.rank ≤ m := by change p.rank + 1 ≤ m; unfold m; omega
  have hq : q.rank ≤ m := by unfold m; omega
  unfold imp Accepts
  dsimp only
  rw [combine_or, atRank_iff _ hp, atRank_iff _ hq, neg_at, ← imp_iff_not_or]
  rfl

def exclude (p : Query) : Query := ⟨p.rank + 1, app Horn.curryConsumer p.body⟩

theorem exclude_at (p : Query) (x : Completion) :
    p.exclude.Accepts x ↔ ∀ y, ¬ p.Accepts (pair x y) := by
  simp only [exclude, Accepts, holds_step, Horn.curry_at]

def all (p : Query) := (p.neg.pull (concrete.push concrete.tl concrete.hd)).exclude

theorem all_at (p : Query) (x : Completion) :
    p.all.Accepts x ↔ ∀ y, p.Accepts (pair y x) := by
  simp only [all, exclude_at, pull_at, neg_at, push_at, hd_pair, tl_pair, not_not]

/-- A challenge supplies both a datum and the selector certifying it. -/
def over (p : Query) (e : Completion) :=
  let v := comp concrete.hd concrete.tl
  let sel := comp concrete.tl concrete.tl
  let check := eq (comp (app C (guard e)) sel) (comp box v)
  (check.meet (p.neg.pull (concrete.push v concrete.hd))).exclude

theorem over_at (p : Query) {D : Completion → Prop} {e : Completion}
    (he : Enumerates D e) (hs : Selectable D) (x : Completion) :
    (p.over e).Accepts x ↔ ∀ y, D y → p.Accepts (pair y x) := by
  simp only [over, exclude_at, meet_at, pull_at, neg_at, eq_at, push_at, comp_apply, hd_pair, tl_pair]
  constructor
  · intro h y hy
    obtain ⟨q,hq⟩ := (select_box_iff he hs y).mpr hy
    specialize h (pair y q)
    rw [hd_pair, tl_pair] at h
    exact not_not.mp fun hn => h ⟨hq,hn⟩
  rintro h w ⟨hw,hn⟩
  exact hn (h _ ((select_box_iff he hs _).mp ⟨_,hw⟩))

end Query
end Hstar.Observation.Completion.Reflection
