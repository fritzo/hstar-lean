module

public import Hstar.Projection.Computation
import Hstar.Projection.Transfer

/-! # Transfer of polymorphic map identities

Two endomorphisms act freely by prefixing different numerals to lists.
A singleton input exposes their order, which the list decoder preserves.
The trace rule then fuses two maps on arbitrary Scott lists.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Projection.CIC.Maps
open Hstar.Membership Hstar.Membership.Relations Hstar.Membership.Hierarchy
open Representation Reflection Work FirstOrder FirstOrder.Applying

/-- Words are written outermost first. -/
inductive Side where
  | once (w : List Bool)
  | twice (g f : List Bool)

def word : Side → List Bool
  | .once w => w
  | .twice g f => g ++ f

def context : Ctx 13 :=
  ((((Ctx.root.ext (Ctx.root.level 0)).ext (.arr (.var 0) (.var 0))).ext
    (.arr (.var 1) (.var 1))).ext (.list (.var 2)))

def act : List Bool → Exp 16
  | [] => .var 2
  | a :: w => .app (.var (if a then 4 else 5)) (act w)

def body (w : List Bool) : Exp 15 :=
  .lam (.list (.var 5)) (.cons (act w) (.var 0))

def branch (w : List Bool) : Exp 14 :=
  .lam (.list (.var 4)) (body w)

def mapped (w : List Bool) (xs : Exp 13) : Exp 13 :=
  .recur .list (.var 3) .nil (.lam (.var 3) (branch w)) xs

def source : Side → Exp 13
  | .once w => mapped w (.var 0)
  | .twice g f => mapped g (mapped f (.var 0))

def goal (p q : Side) := proves (Exp.eq (source p) (source q))

section
variable (M : Model)

def letters := M.data .list M.nat

def mark (a : Bool) := if a then M.succ M.nil else M.nil

def record : List Bool → M.A
  | [] => M.nil
  | a :: w => M.cons (mark M a) (record w)

def prepend (a : Bool) := M.lam (letters M) (M.cons (mark M a))

theorem named (a : Bool) : M.ok (Graph (M.cons (mark M a))) :=
  (Exp.cons (.var 1) (.var 0)).named M (fun _ : Fin 1 => mark M a)

theorem letter (a : Bool) : M.e (mark M a) M.nat := by
  cases a
  · exact M.natural.1.1
  exact M.successor M.natural.1.1

def env (v : Env M 9) :=
  push (M.cons M.nil M.nil) (push (prepend M true) (push (prepend M false) (push (letters M) v)))

variable {M} {v : Env M 9} (h : Ctx.Good .root M v)
include h

theorem words : M.Least .list M.nat (letters M) :=
  let c := (Ctx.frame h).small 0
  (M.list_small c (M.nat_small c)).2

theorem member (w : List Bool) : M.e (record M w) (letters M) := by
  induction w with
  | nil => exact (words h).1.1
  | cons a w ih => exact (words h).1.2 _ (letter M a) _ ih

theorem allowed (a : Bool) : M.e (prepend M a) (M.pi (letters M) (fun _ => letters M)) := by
  have c := (Ctx.frame h).small 0
  have i := (M.list_small c (M.nat_small c)).1
  apply ((Exp.pi_mem (a := .var 0) (b := .var 1) (v := fun _ : Fin 1 => letters M)
    c i (fun _ _ => i)).2 _).mpr
  refine ⟨M.eta (named M a),fun x j => ?_⟩
  exact (M.beta (named M a) j).symm ▸ (words h).1.2 _ (letter M a) _ j

theorem outer : M.Least .list (letters M) (M.data .list (letters M)) :=
  let c := (Ctx.frame h).small 0
  (M.list_small c (M.list_small c (M.nat_small c)).1).2

theorem good : context.Good M (env M v) := by
  have c := (Ctx.frame h).small 0
  exact ⟨⟨⟨⟨h,(M.list_small c (M.nat_small c)).1⟩,allowed h false⟩,allowed h true⟩,
    (outer h).1.2 _ (words h).1.1 _ (outer h).1.1⟩

theorem order (w t : List Bool) :
    (act w).run M (push M.nil (push M.nil (push (record M t) (env M v)))) =
      record M (w ++ t) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have j : (act (a :: w)).run M (push M.nil (push M.nil (push (record M t) (env M v)))) =
        M.app (prepend M a) ((act w).run M (push M.nil (push M.nil (push (record M t) (env M v))))) := by
      cases a <;> rfl
    rw [j,ih]
    exact M.beta (named M a) (member h (w ++ t))

theorem singleton (w t : List Bool) (xs : Exp 13)
    (e : xs.run M (env M v) = M.cons (record M t) M.nil) :
    (mapped w xs).run M (env M v) = M.cons (record M (w ++ t)) M.nil := by
  let u := env M v
  let s := (Exp.lam (.var 3) (branch w)).run M u
  change M.recur .list (letters M) M.nil s (xs.run M (env M v)) = _
  rw [e]
  change M.recur .list (letters M) M.nil s (M.node .list (record M t) M.nil) = _
  rw [M.iota_node (outer h) _ _ (member h t) (outer h).1.1,M.iota_nil]
  change M.app (M.app (M.app s _) _) _ = _
  have a : M.app s (record M t) = (branch w).run M (push (record M t) u) :=
    M.beta ((branch w).named M u) (member h t)
  let v' := push (record M t) u
  have b : M.app ((branch w).run M v') M.nil = (body w).run M (push M.nil v') :=
    M.beta ((body w).named M v') (outer h).1.1
  rw [a,b]
  exact (M.beta ((Exp.cons (act w) (.var 0)).named M (push M.nil v')) (outer h).1.1).trans
    (congrArg (fun x => M.cons x M.nil) (order h w t))

theorem observe (p : Side) : (source p).run M (env M v) = M.cons (record M (word p)) M.nil := by
  cases p with
  | once w => simpa only [List.append_nil,source,word] using singleton h w [] (.var 0) rfl
  | twice g f =>
    have i := singleton h f [] (.var 0) rfl
    rw [List.append_nil] at i
    exact singleton h g f _ i

end

section
variable {z l : Completion} (h : Witness concrete z)

def label (a : Bool) : Completion := (show Data concrete z from mark (model h) a).val

theorem distinct : Function.Injective (label h) := by
  intro a b e
  have i : mark (model h) a = mark (model h) b := Subtype.ext e
  have k := (model h).ne_nil .nat (model h).nil (model h).nil
  cases a <;> cases b
  · rfl
  · exact (k i.symm).elim
  · exact (k i).elim
  rfl

theorem decode (r : Lists.Link concrete z l) (w : List Bool) :
    Lists.read concrete l (DataTerms.value .identity)
      (show Data concrete z from record (model h) w).val = listName (label h) w := by
  let M := model h
  induction w with
  | nil => exact r.nil _ M.empty _
  | cons a w ih =>
    have p := r.cell (mark M a) (record M w) (record M (a :: w))
      ⟨_,M.pair_mem _ _,M.pair_mem _ _⟩ (DataTerms.value .identity)
    rw [ih] at p
    refine p.trans ?_
    change app (app (DataTerms.value ScottData.cons)
      (app (DataTerms.value .identity) (label h a))) (listName (label h) w) = _
    rw [ScottData.vi]
    rfl

end

theorem separate {p q : Side} (d : Derives context (goal p q)) : word p = word q := by
  obtain ⟨_,z,h,g,_,_,l,r⟩ := (levels_iff _).mp levels_true
  let M := model h
  obtain ⟨v,k⟩ := M.frame_exists g
  have e : (source p).run M (env M v) = (source q).run M (env M v) :=
    (M.true_iff _).mp (valid d M _ (good k))
  rw [observe k,observe k] at e
  apply list_injective (distinct h)
  rw [← decode h r,← decode h r,(M.inject e).1]

theorem reversed : ¬ Derives context (goal (.twice [true] [false]) (.once [false, true])) :=
  fun d => (by decide : word (.twice [true] [false]) ≠ word (.once [false, true])) (separate d)

open scoped Algebra
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "v(" t ")" => (Algebra.denote t : Audit.Open)

variable (f g : Term)

def atom (a : Bool) := if a then g else f

def program : List Bool → Term
  | [] => .identity
  | [a] => atom f g a
  | a :: b :: w => atom f g a ◆ program (b :: w)

theorem action (a : Bool) (w : List Bool) (x : Audit.Open) :
    v(program f g (a :: w)) ⬝ x = v(atom f g a) ⬝ (v(program f g w) ⬝ x) := by
  cases w with
  | nil => rw [program,program,Algebra.identity_apply]
  | cons => rw [program,Audit.compose]

def append (u w : List Bool) :
    Eqn (program f g u ◆ program f g w) (program f g (u ++ w)) := by
  apply compute
  apply Audit.open_base.ext
  intro x
  rw [Audit.compose]
  induction u with
  | nil => rw [program,Algebra.identity_apply,List.nil_append]
  | cons a u ih => rw [List.cons_append,action,ih,action]

def output : Side → Term
  | .once w => mapList (program f g w)
  | .twice u w => mapList (program f g u) ◆ mapList (program f g w)

def normalize (p : Side) :
    Eqn (lists ▹ output f g p) (lists ▹ mapList (program f g (word p))) := by
  cases p with
  | once w => exact .refl _
  | twice u w =>
    exact (mapComp (program f g w) (program f g u)).trans
      ((foldOp .k ((Deduction.refl ScottData.cons).comp (append f g u w))).arg lists)

def query (p q : Side) : Query := ⟨overLists,output f g p,output f g q⟩

theorem local_in : Projection.theory ⊆ Representation.bundle := by
  intro t i
  rcases List.mem_append.mp i with j | j
  · rcases List.mem_append.mp j with h | h
    · apply Arithmetic.core_in
      obtain ⟨r,m,rfl⟩ := List.mem_map.mp h
      apply List.mem_map_of_mem
      exact (List.mem_append.mp m).elim (List.mem_append_left _)
        (fun u => List.mem_append_right _ (.tail _ (List.mem_append_left _ u)))
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ h))
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ j))

theorem project {p q : Side} (d : Derives context (goal p q)) :
    Arithmetic.Projects levels (query f g p q) := by
  have i := normalize f g p
  rw [separate d] at i
  have e := (i.trans (normalize f g q).symm).proves
  exact ⟨Arithmetic.publish (Signed.lift local_in e),Signed.lift local_in e⟩

theorem mapMap (d : Derives context (goal (.twice [true] [false]) (.once [true, false]))) :
    Arithmetic.Projects levels (maps f g) :=
  project f g d

end Hstar.Observation.Completion.Projection.CIC.Maps
