module

public import Hstar.Projection.Calculus
public import Hstar.Projection.Polynomial
import Hstar.Oracle.UniverseGraph
import Hstar.Oracle.MembershipSound

/-! # Transfer of bounded dependent judgments

Close the typing context universally over the internal sets. The frame
requires eight nested universes and one common choice graph. A membership
path supplies a frame, independently of the judgment being transferred.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Projection.CIC
open Hstar.Membership Hstar.Membership.Relations Hstar.Membership.Hierarchy
open Reflection Work
variable {n : ℕ}

namespace Test
def valid : Test n :=
  ⟨fun _ _ => True,.all (.eq 0 0),fun _ _ => iff_true_intro fun _ => rfl⟩

def many (p : Fin 8 → Test n) : Test n :=
  (List.finRange 8).foldr (fun i q => (p i).conj q) valid

theorem many_iff (p : Fin 8 → Test n) (M : Model) (v : Env M n) :
    (many p).run M v ↔ ∀ i, (p i).run M v := by
  have h (l : List (Fin 8)) :
      (l.foldr (fun i q => (p i).conj q) valid).run M v ↔ ∀ i ∈ l, (p i).run M v := by
    induction l with
    | nil => simp [valid]
    | cons i l ih =>
      simp only [List.mem_cons,forall_eq_or_imp]
      exact and_congr Iff.rfl ih
  simpa [many] using h (List.finRange 8)

def small (i : Fin n) : Test n :=
  ⟨fun M v => Cover M.e M.ok (v i),universeAt.rename (fun _ => i),fun M v => by
    rw [Hstar.Membership.Source.rename_truth,universe_iff]
    exact (cover_iff M.laws _).symm⟩

def choose (u f : Exp n) : Test n :=
  .all ((Exp.mem (.var 0) u.wk).imp
    ((Test.ex (Exp.mem (.var 0) (.var 1))).imp
      (Exp.mem (.app f.wk (.var 0)) (.var 0))))

def order (i j : Fin 8) : Test 9 :=
  if i < j then Exp.mem (.var i.succ) (.var j.succ) else valid

theorem order_iff (M : Model) (v : Env M 9) (i j) :
    (order i j).run M v ↔ (i < j → M.e (v i.succ) (v j.succ)) := by
  unfold order
  split
  · rename_i h
    exact (imp_iff_right h).symm
  rename_i h
  exact iff_of_true trivial (fun i => (h i).elim)

def frame : Test 9 :=
  (many (fun i => small i.succ)).conj
    ((many (fun i => many (order i))).conj (many fun i => choose (.var i.succ) (.var 0)))

theorem frame_iff (M : Model) (v : Env M 9) :
    frame.run M v ↔ Ctx.Frame .root M v := by
  simp only [frame,conj,many_iff,order_iff]
  exact ⟨fun ⟨i,j,k⟩ => ⟨i,j,k⟩,fun h => ⟨h.small,h.higher,h.choose⟩⟩

end Test

def Ctx.test : {n : ℕ} → Ctx n → Test n
  | _, .root => .frame
  | _, .ext g a => g.test.wk.conj (Exp.mem (.var 0) a.wk)

theorem Ctx.test_iff (g : Ctx n) (M : Model) (v : Env M n) :
    g.test.run M v ↔ g.Good M v := by
  induction g with
  | root => exact Test.frame_iff ..
  | ext _ _ ih => exact and_congr (ih _) Iff.rfl

def close : {n : ℕ} → Formula n → Sentence
  | 0,p => p
  | _ + 1,p => close (.all p)

theorem close_iff {A : Type} (e : Rel A) (p : Formula n) :
    holds e (close p) ↔ ∀ v, p.trueAt e v := by
  induction n with
  | zero =>
    exact ⟨fun h v => (show Fin.elim0 = v by funext i; exact i.elim0) ▸ h,fun i => i _⟩
  | succ n ih =>
    rw [close,ih]
    refine ⟨fun k v => ?_,fun k v x => k (push x v)⟩
    have d : push (v 0) (v ∘ Fin.succ) = v := by funext i; cases i using Fin.cases <;> rfl
    rw [← d]
    exact k _ _

def statement (g : Ctx n) (j : Judgment n) := close (g.test.imp j.read).code

theorem statement_iff (g : Ctx n) (j : Judgment n) (M : Model) :
    holds M.e (statement g j) ↔ ∀ v, g.Good M v → j.Holds M v := by
  rw [statement,close_iff]
  refine forall_congr' fun v => (Test.spec ..).trans ?_
  exact imp_congr (g.test_iff ..) (j.meaning ..)

def target (g : Ctx n) (j : Judgment n) :=
  FirstOrder.Key.term (Core.statement (statement g j).shift)

theorem transfer {g : Ctx n} {j : Judgment n} (d : Derives g j) :
    Proves Unified.bundle (truth (target g j)) := by
  apply Unified.introduce
  intro A e t v h
  rw [FirstOrder.Indexed.Rule.ofFormula_iff,Formula.shift,Hstar.Membership.Source.rename_truth]
  let M : Model := ⟨A,e,FirstOrder.Indexed.Named t,h.ambient⟩
  have k := (statement_iff g j M).mpr (valid d M)
  rwa [show v ∘ Fin.succ = (Fin.elim0 : Fin 0 → A) by funext i; exact i.elim0]

theorem linked {g : Ctx n} {j : Judgment n} (d : Derives g j) :
    Representation.Identity.Internal (statement g j) := by
  apply Representation.Identity.introduce
  intro B _ o _ z _ _ h _ _
  let M : Model := ⟨_,_,_,h.selection⟩
  exact (statement_iff g j M).mpr (valid d M)

namespace Model
variable (M : Model)

theorem stack {x} (h : Trail M.e (passes M.e) n x) :
    ∃ u : Fin (n + 1) → M.A, u 0 = x ∧
      (∀ i, Cover M.e M.ok (u i)) ∧ ∀ i j, i < j → M.e (u j) (u i) := by
  induction n generalizing x with
  | zero =>
    refine ⟨fun _ => x,rfl,fun _ => (cover_iff M.laws _).mpr h,?_⟩
    exact fun i j k => (by omega)
  | succ n ih =>
    obtain ⟨p,y,i,q⟩ := h
    obtain ⟨u,rfl,k,l⟩ := ih q
    have c := (cover_iff M.laws _).mpr p
    refine ⟨push x u,rfl,?_,?_⟩
    · intro t
      cases t using Fin.cases with
      | zero => exact c
      | succ a => exact k a
    intro a b j
    cases b using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ j).elim
    | succ b =>
      cases a using Fin.cases with
      | zero =>
        by_cases t : b = 0
        · subst b; exact i
        exact c.trans _ i _ (l 0 b (Fin.pos_of_ne_zero t))
      | succ a => exact l a b (Fin.succ_lt_succ_iff.mp j)

theorem frame_exists (h : holds M.e (chain 8)) : ∃ v, Ctx.Good .root M v := by
  obtain ⟨x,p⟩ := extract h
  obtain ⟨u,_,s,k⟩ := M.stack p
  obtain ⟨c,t⟩ := M.choice (u 0)
  let v := push c (fun i : Fin 8 => u i.rev)
  refine ⟨v,show Ctx.Frame .root M v from ⟨fun i => s i.rev,?_,?_⟩⟩
  · intro i j l
    exact k j.rev i.rev (Fin.rev_lt_rev.mpr l)
  intro i a g m
  change M.e a (u i.rev) at g
  by_cases r : i.rev = 0
  · exact t a (r ▸ g) m
  exact t a ((s 0).trans _ (k 0 i.rev (Fin.pos_of_ne_zero r)) _ g) m

end Model


theorem consistent : ¬ Derives .root (proves .nil) := by
  intro d
  obtain ⟨_,z,h,g,_⟩ := (Representation.levels_iff _).mp Representation.levels_true
  let M : Model := ⟨_,_,_,h.selection⟩
  obtain ⟨v,k⟩ := M.frame_exists g
  exact M.empty _ (valid d M v k)

theorem Raw.transfer {g : Ctx n} {p : Raw n} (d : Raw.Proved g p) :
    Proves Unified.bundle (truth (target g (proves p.emit))) := CIC.transfer d.2

namespace Examples

/-- Identity applied to a noncomputable choice. The proof of nonemptiness
is erased, and the chosen numeral need not be zero. -/
def chosen : Exp 9 := .app Ctx.root.selector .nat

def choiceGoal : Exp 9 :=
  .eq (.app (.lam .nat (.var 0)) chosen) chosen

theorem choiceDerivation : Derives .root (proves choiceGoal) := by
  have t : Derives .root (.has chosen .nat) := .choice (.nat 0) (.existsIntro .zero)
  exact .eqSymm (.eqIntro t (.symm (.trans (.beta .var t) (.instVar _))))

theorem choiceTransfer :
    Proves Unified.bundle (truth (target .root (proves choiceGoal))) :=
  transfer choiceDerivation

/-- The quotient reduction is valid for every relation and respecting map.
No representative is fixed by the source calculation. -/
theorem quotient {g : Ctx n} {d r f x b : Exp n} {i : Fin 8}
    (a : Derives g (.has d (g.level i))) (j : Derives g (.has r (.rel d)))
    (t : Derives g (.has x d)) (u : Derives g (.has f (.arr d b)))
    (s : Derives g (proves (.proof (Exp.respects d r f)))) :
    Derives g (proves (.eq (.lift g.selector f (.classOf d r x)) (.app f x))) :=
  .eqIntro (.lift a u s (.mk j t)) (.liftMk a t s)

theorem quotientTransfer {g : Ctx n} {d r f x b : Exp n} {i : Fin 8}
    (a : Derives g (.has d (g.level i))) (j : Derives g (.has r (.rel d)))
    (t : Derives g (.has x d)) (u : Derives g (.has f (.arr d b)))
    (s : Derives g (proves (.proof (Exp.respects d r f)))) :
    Proves Unified.bundle (truth (target g
      (proves (.eq (.lift g.selector f (.classOf d r x)) (.app f x))))) :=
  transfer (quotient a j t u s)

end Examples

end Hstar.Observation.Completion.Projection.CIC
