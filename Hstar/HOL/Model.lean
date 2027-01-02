module

public import Hstar.Projection.Quotient
import Hstar.Oracle.UniverseGraph

/-! # Simple types in a callable set model

Function spaces are sets of internal graphs. Selection on membership supplies
one choice relation, restricted to a set whenever a graph is needed.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.HOL
open Hstar.Membership Hstar.Membership.Relations Hstar.Membership.Hierarchy
open Projection.CIC

namespace Sets
variable (M : Model)

def InhabitedSet (a : M.A) := ∃ x, M.e x a
def TrueAt (p : M.A) := M.e M.nil p
def arr (a b : M.A) := M.pi a (fun _ => b)

theorem truth (p : Prop) : TrueAt M (M.proof p) ↔ p :=
  (M.proof_mem ..).trans (and_iff_right rfl)

theorem bool_eq {p q : M.A} (i : M.e p M.prop) (j : M.e q M.prop) :
    p = q ↔ (TrueAt M p ↔ TrueAt M q) := by
  refine ⟨by rintro rfl; rfl,fun h => M.zfc.ext _ _ fun x => ?_⟩
  by_cases k : x = M.nil
  · subst x
    exact h
  exact iff_of_false (fun t => k ((M.prop_mem _).mp i _ t)) (fun t => k ((M.prop_mem _).mp j _ t))

theorem bool_cases (x : M.A) : M.e x M.prop ↔ x = M.proof True ∨ x = M.proof False := by
  constructor
  · intro i
    by_cases h : TrueAt M x
    · exact .inl ((bool_eq M i (M.proof_type _)).mpr ((iff_true_intro h).trans (truth ..).symm))
    exact .inr ((bool_eq M i (M.proof_type _)).mpr ((iff_false_intro h).trans (truth ..).symm))
  rintro (rfl|rfl) <;> exact M.proof_type _

theorem arr_mem (a b f : M.A) : M.e f (arr M a b) ↔ M.Section a (fun _ => b) f := by
  have name : M.ok (fun t _ => M.Section a (fun _ => b) t) := by
    have h := (Exp.sections (.var 0) (.var 2)).named M (push a (push b Fin.elim0))
    exact transport h fun _ _ => Exp.sections_iff ..
  obtain ⟨p,h⟩ := M.zfc.power (M.mix (M.pair a (M.mix (M.pair a b))))
  apply M.set_mem (M.cuts name (a := p) ?_)
  intro g j
  apply (h _).mpr
  intro t k
  rw [j.1,M.lam_mem _ (M.app_named _)] at k
  obtain ⟨x,i,rfl⟩ := k
  exact M.pair_bound i (M.pair_bound i (j.2 x i))

theorem lambda {a b : M.A} {f : M.A → M.A} (h : M.ok (Graph f))
    (k : ∀ x, M.e x a → M.e (f x) b) : M.e (M.lam a f) (arr M a b) :=
  (arr_mem ..).mpr ⟨M.eta h,fun x i => (M.beta h i).symm ▸ k x i⟩

theorem apply_mem {a b f x : M.A} (h : M.e f (arr M a b)) (i : M.e x a) :
    M.e (M.app f x) b := ((arr_mem ..).mp h).2 x i

theorem ext {a b f g : M.A} (i : M.e f (arr M a b)) (j : M.e g (arr M a b))
    (h : ∀ x, M.e x a → M.app f x = M.app g x) : f = g := by
  rw [((arr_mem ..).mp i).1,((arr_mem ..).mp j).1]
  apply M.zfc.ext
  intro z
  rw [M.lam_mem _ (M.app_named _),M.lam_mem _ (M.app_named _)]
  exact exists_congr fun x => and_congr_right fun u => by rw [h _ u]

/-- The same named subrelation of membership works at every type. -/
def selection := (M.laws.select M.sets.rows).choose

theorem restrict (u : M.A) : ∃ c, ∀ x y,
    Rows.Cell M.e c x y ↔ M.e x u ∧ selection M x y :=
  graph_set M.sets (M.laws.select M.sets.rows).choose_spec.1
    (M.laws.select M.sets.rows).choose_spec.2.1.single u

def power (a : M.A) := (M.zfc.power a).choose
def selector (a : M.A) := (restrict M (power M a)).choose

theorem selected {a d : M.A} (i : ∀ x, M.e x d → M.e x a) (j : InhabitedSet M d) :
    selection M d (M.app (selector M a) d) := by
  obtain ⟨x,h⟩ := j
  have k : Selects M.e (rev M.e) (selection M) := (M.laws.select M.sets.rows).choose_spec.2.1
  obtain ⟨y,t⟩ := k.hit d x h
  have e : M.app (selector M a) d = y := M.picks fun b =>
    ((restrict M (power M a)).choose_spec d b).trans
      ⟨fun g => k.single _ _ _ g.2 t,by rintro rfl; exact ⟨((M.zfc.power a).choose_spec d).mpr i,t⟩⟩
  rw [e]
  exact t

theorem selects {a d : M.A} (i : ∀ x, M.e x d → M.e x a) (j : InhabitedSet M d) :
    M.e (M.app (selector M a) d) d :=
  (M.laws.select M.sets.rows).choose_spec.2.1.sub _ _ (selected M i j)

theorem coherent {a b d : M.A} (i : ∀ x, M.e x d → M.e x a)
    (j : ∀ x, M.e x d → M.e x b) (k : InhabitedSet M d) :
    M.app (selector M a) d = M.app (selector M b) d :=
  (M.laws.select M.sets.rows).choose_spec.2.1.single _ _ _ (selected M i k) (selected M j k)

/-- Select from the satisfying subset, falling back to the entire type. -/
def accepts (a p x : M.A) := M.e x a ∧
  ((∃ y, M.e y a ∧ TrueAt M (M.app p y)) → TrueAt M (M.app p x))

def pool (a p : M.A) := M.set (accepts M a p)
def pick (a p : M.A) := M.app (selector M a) (pool M a p)
def choice (a : M.A) := M.lam (arr M a M.prop) (pick M a)

private def candidates : Test 3 :=
  (Exp.mem (.var 0) (.var 2)).conj
    ((Test.ex ((Exp.mem (.var 0) (.var 3)).conj
      (Exp.mem .nil (.app (.var 2) (.var 0))))).imp (Exp.mem .nil (.app (.var 1) (.var 0))))

theorem pick_named (a : M.A) : M.ok (Graph (pick M a)) := by
  let u : Exp 3 := .app (.var 2) (candidates.collect.ren Fin.castSucc)
  have h := u.named M (push a (push (selector M a) Fin.elim0))
  apply transport h
  intro p x
  simp only [u,Exp.app,Exp.aliasOf,Exp.ren,Test.collect_run]
  rfl

theorem pick_spec {a : M.A} (h : InhabitedSet M a) (p : M.A) :
    accepts M a p (pick M a p) := by
  have k : M.ok (fun x _ => accepts M a p x) := candidates.named M (push p (push a Fin.elim0))
  have e := M.set_mem (M.cuts k (fun _ i => i.1))
  apply (e _).mp
  apply selects M (a := a) (fun x i => ((e x).mp i).1)
  by_cases j : ∃ y, M.e y a ∧ TrueAt M (M.app p y)
  · obtain ⟨x,i,t⟩ := j
    exact ⟨x,(e x).mpr ⟨i,fun _ => t⟩⟩
  obtain ⟨x,i⟩ := h
  exact ⟨x,(e x).mpr ⟨i,fun a => (j a).elim⟩⟩

theorem choice_mem {a : M.A} (h : InhabitedSet M a) :
    M.e (choice M a) (arr M (arr M a M.prop) a) :=
  lambda M (pick_named M a) fun p _ => (pick_spec M h p).1

theorem select_ax {a p x : M.A} (j : M.e p (arr M a M.prop))
    (i : M.e x a) (h : TrueAt M (M.app p x)) :
    TrueAt M (M.app p (M.app (choice M a) p)) := by
  rw [choice,M.beta (pick_named M a) j]
  exact (pick_spec M ⟨x,i⟩ p).2 ⟨x,i,h⟩

theorem infinity : ∃ f, M.e f (arr M M.nat M.nat) ∧
    (∀ x, M.e x M.nat → ∀ y, M.e y M.nat → M.app f x = M.app f y → x = y) ∧
    ∃ z, M.e z M.nat ∧ ∀ x, M.e x M.nat → M.app f x ≠ z := by
  have k : M.ok (Graph M.succ) := (Exp.succ (.var 0)).named M Fin.elim0
  have j : M.e M.nil (M.labels .nat M.nil) := (M.pair_mem ..).mpr (.inl rfl)
  refine ⟨M.lam M.nat M.succ,lambda M k (M.natural.1.2 _ j),?_,M.nil,M.natural.1.1,?_⟩
  · intro x i y l h
    rw [M.beta k i,M.beta k l] at h
    exact (M.node_inj .nat j j (x := x) (y := y) h).2
  intro x i
  rw [M.beta k i]
  exact M.ne_nil .nat M.nil x

/-- The two type definition equations for an internal predicate. -/
structure Definition (a p d r s : M.A) : Prop where
  inhabited : InhabitedSet M d
  absType : M.e r (arr M a d)
  repType : M.e s (arr M d a)
  cancel : ∀ x, M.e x d → M.app r (M.app s x) = x
  range : ∀ y, M.e y a → (TrueAt M (M.app p y) ↔ M.app s (M.app r y) = y)

theorem typedef {a p x : M.A} (i : M.e x a) (h : TrueAt M (M.app p x)) :
    ∃ d r s, Definition M a p d r s := by
  let d := pool M a p
  have k : M.ok (fun z _ => accepts M a p z) := candidates.named M (push p (push a Fin.elim0))
  have mem (y : M.A) : M.e y d ↔ M.e y a ∧ TrueAt M (M.app p y) :=
    (M.set_mem (M.cuts k (fun _ j => j.1)) y).trans
      (and_congr Iff.rfl ⟨fun f => f ⟨x,i,h⟩,fun f _ => f⟩)
  have ne : InhabitedSet M d := ⟨x,(mem _).mpr ⟨i,h⟩⟩
  let test (y : M.A) := M.lam d (fun z => M.proof (z = y))
  let back (y : M.A) := pick M d (test y)
  have named (y : M.A) : M.ok (Graph (fun z => M.proof (z = y))) :=
    (Exp.eq (.var 0) (.var 1)).named M (push y Fin.elim0)
  have backNamed : M.ok (Graph back) := by
    let t : Exp 3 := .lam (.var 1) (.eq (.var 0) (.var 1))
    have g := (Exp.app (.var 2) t).named M (push d (push (choice M d) Fin.elim0))
    apply transport g
    intro y z
    change M.app (choice M d) (test y) = z ↔ _
    have u : M.e (test y) (arr M d M.prop) :=
      lambda M (named y) (fun _ _ => M.proof_type _)
    rw [choice,M.beta (pick_named M d) u]
    rfl
  have into (y : M.A) : M.e (back y) d := (pick_spec M ne (test y)).1
  have fix (y : M.A) (j : M.e y d) : back y = y := by
    have u : TrueAt M (M.app (test y) y) := by
      unfold test; rw [M.beta (named y) j,truth]
    have v : TrueAt M (M.app (test y) (back y)) := (pick_spec M ne (test y)).2 ⟨y,j,u⟩
    unfold test at v; rwa [M.beta (named y) (into y),truth] at v
  refine ⟨d,M.lam a back,M.lam d id,ne,lambda M backNamed (fun y _ => into y),
    lambda M (f := id) M.sets.eq (fun _ j => ((mem _).mp j).1),?_,?_⟩
  · intro y j
    rw [M.beta (f := id) M.sets.eq j,id_eq,M.beta backNamed ((mem _).mp j).1,fix y j]
  intro y j
  rw [M.beta backNamed j,M.beta (f := id) M.sets.eq (into y),id_eq]
  exact ⟨fun u => fix _ ((mem _).mpr ⟨j,u⟩),fun u => ((mem y).mp (u ▸ into y)).2⟩

end Sets
end Hstar.Observation.Completion.HOL
