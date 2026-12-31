module

public import Hstar.KernelRun.Index

/-! # An executable compiler for the least model of a finite tree Horn theory -/

@[expose] public section
namespace Hstar.KernelRun

open Observation (Behavior)
open Observation.Behavior
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app
open Observation.Completion.Reflection.Work hiding embed
local notation "BOT" => Term.bottom
open KernelQuote
open Observation.Completion (embed)

/-! ## A tree presentation of finite Horn rules -/

namespace Reg

/-- Replace the whole input register by a selected part of a larger state. -/
def atInput (z : Reg) : Reg → Reg
  | .input => z
  | .lit t => .lit t
  | .pair a b => .pair (atInput z a) (atInput z b)
  | .left a => .left (atInput z a)
  | .right a => .right (atInput z a)
  | .branch a b c => .branch (atInput z a) (atInput z b) (atInput z c)

theorem atInput_spec (x : QuotedTree) (z r : Reg) :
    get x (atInput z r) = get (get x z) r := by
  induction r <;> simp_all [atInput,get]

end Reg

namespace Horn

/-- An arbitrary tree supplies a shared substitution. Both sides use it. -/
structure Clause where
  inputs : List Reg
  output : Reg
  deriving Repr

abbrev Theory := List Clause

inductive Derives (s : Theory) : QuotedTree → Prop where
  | fire {c : Clause} (i : c ∈ s) (x : QuotedTree)
      (h : ∀ r ∈ c.inputs, Derives s (Reg.get x r)) : Derives s (Reg.get x c.output)

inductive Task where
  | prove (goal : QuotedTree)
  | same (a b : QuotedTree)
  deriving Repr

def Task.Good (s : Theory) : Task → Prop
  | .prove g => Derives s g
  | .same a b => a = b

def Task.code : Task → QuotedTree
  | .prove g => .node .leaf g
  | .same a b => .node (.node a b) .leaf

def stack : List Task → QuotedTree
  | [] => .leaf
  | h :: t => .node h.code (stack t)

def state (l : List Task) (w : QuotedTree) := QuotedTree.node (stack l) w

def requests (c : Clause) (x : QuotedTree) :=
  c.inputs.map fun r => Task.prove (Reg.get x r)

def expand (c : Clause) (g x : QuotedTree) (l : List Task) :=
  Task.same g (Reg.get x c.output) :: requests c x ++ l

def number : QuotedTree → Nat
  | .leaf => 0
  | .node _ b => number b + 1

theorem number_nat (n : Nat) : number (TreeCode.nat n) = n := by
  induction n <;> simp_all [number,TreeCode.nat]

/-- An instruction chooses one clause and provides its substitution. -/
def push (n : Nat) (x w : QuotedTree) := QuotedTree.node (.node (TreeCode.nat n) x) w

end Horn

/-! ## A finite stack machine for proof checking over arbitrary Horn rules -/

namespace Horn

/-- Left field is a stack of tasks, right field the unused proof stream. -/
def jobs := Reg.input.left
def job := jobs.left
def more := jobs.right
def proof := Reg.input.right
def choice := proof.left.left
def data := proof.left.right
def empty := Reg.lit .leaf

def enqueue (a b l : Reg) := Reg.pair (.pair (.pair a b) empty) l

def add : List Reg → Reg
  | [] => more
  | r :: rs => .pair (.pair empty (Reg.atInput data r)) (add rs)

def attempt (c : Clause) : Block :=
  .jump (.pair (enqueue job.right (Reg.atInput data c.output) (add c.inputs)) proof.right)

def visit (s : Theory) : Block :=
  .branch proof .reject (Tape.lookup (s.map attempt) choice)

def compareTask : Block :=
  let a := job.left.left
  let b := job.left.right
  .branch a
    (.branch b (.jump (.pair more proof)) .reject)
    (.branch b .reject (.jump (.pair
      (enqueue a.left b.left (enqueue a.right b.right more)) proof)))

def loop (s : Theory) : Block :=
  .branch jobs (.branch proof .accept .reject) (.branch job.left (visit s) compareTask)

def checker (s : Theory) : Machine :=
  ⟨.pair (.pair (.pair empty Reg.input.left) empty) Reg.input.right,loop s⟩

theorem lower_add (g u w : QuotedTree) (l : List Task) (rs : List Reg) :
    Reg.get (state (.prove g :: l) (.node u w)) (add rs) =
      stack ((rs.map fun r => Task.prove (Reg.get (right u) r)) ++ l) := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    rw [add,Reg.get,ih,Reg.get,Reg.atInput_spec]
    rfl

theorem at_number (bs : List Block) (x : QuotedTree) (z : Reg) :
    Block.step x (Tape.lookup bs z) =
      Block.step x (bs[number (Reg.get x z)]?.getD .reject) := by
  induction bs generalizing z with
  | nil => rfl
  | cons b bs ih =>
    rw [Tape.lookup,Block.step]
    cases h : Reg.get x z with
    | leaf => rfl
    | node u v =>
      rw [ite_eq_right (fun e => nomatch e),ih, Reg.get,h]
      rfl

theorem attempt_step (c : Clause) (g u w : QuotedTree) (l : List Task) :
    Block.step (state (.prove g :: l) (.node u w)) (attempt c) =
      .resume (state (expand c g (right u) l) w) := by
  rw [attempt,Block.step,Reg.get,enqueue,Reg.get,lower_add,Reg.get,Reg.get,Reg.atInput_spec]
  rfl

theorem prove_step (s : Theory) (g u w : QuotedTree) (l : List Task) :
    Block.step (state (.prove g :: l) (.node u w)) (loop s) =
      match s[number (left u)]? with
      | none => .reject
      | some c => .resume (state (expand c g (right u) l) w) := by
  let z := state (.prove g :: l) (.node u w)
  change Block.step z (Tape.lookup (s.map attempt) choice) = _
  rw [at_number,List.getElem?_map]
  change Block.step z ((s[number (left u)]?.map attempt).getD .reject) = _
  cases s[number (left u)]? with
  | none => rfl
  | some c => exact attempt_step c g u w l

end Horn

/-! ## Soundness on arbitrary certificate trees, including malformed steps -/

namespace Horn

variable {s : Theory}

def Good (s : Theory) (l : List Task) := ∀ a ∈ l, Task.Good s a

theorem good_nil : Good s [] := fun _ h => nomatch h

theorem good_cons {a : Task} {l : List Task} :
    Good s (a :: l) ↔ Task.Good s a ∧ Good s l := by
  simp [Good]

theorem good_expand {g x : QuotedTree} {c : Clause} {l : List Task}
    (i : c ∈ s) (h : Good s (expand c g x l)) : Good s (.prove g :: l) := by
  obtain ⟨e,j⟩ := good_cons.mp h
  change g = Reg.get x c.output at e
  subst g
  refine good_cons.mpr ⟨Derives.fire i x ?_,fun t ht => j t (List.mem_append_right _ ht)⟩
  intro r hr
  exact j _ (List.mem_append_left _ (List.mem_map_of_mem hr))

theorem equal_leaf (s : Theory) (l : List Task) (w : QuotedTree) :
    Block.step (state (.same .leaf .leaf :: l) w) (loop s) = .resume (state l w) := rfl

theorem equal_nodes (s : Theory) (l : List Task) (w a b c d : QuotedTree) :
    Block.step (state (.same (.node a b) (.node c d) :: l) w) (loop s) =
      .resume (state (.same a c :: .same b d :: l) w) := rfl

theorem end_step {l : List Task} {w : QuotedTree}
    (h : Block.step (state l w) (loop s) = .accept) : Good s l := by
  cases l with
  | nil => exact good_nil
  | cons a l =>
    cases a with
    | same u v => cases u <;> cases v <;> contradiction
    | prove g =>
      cases w with
      | leaf => contradiction
      | node u v =>
        rw [prove_step] at h
        split at h <;> contradiction

theorem back_step {l : List Task} {w y : QuotedTree}
    (h : Block.step (state l w) (loop s) = .resume y)
    (k : ∀ l w, state l w = y → Good s l) : Good s l := by
  cases l with
  | nil => cases w <;> contradiction
  | cons a l =>
    cases a with
    | same u v =>
      cases u <;> cases v
      · rw [equal_leaf] at h
        exact good_cons.mpr ⟨rfl,k _ _ (Signal.resume.inj h)⟩
      · contradiction
      · contradiction
      rw [equal_nodes] at h
      have a := k _ _ (Signal.resume.inj h)
      simp only [good_cons,Task.Good,QuotedTree.node.injEq] at a ⊢
      exact ⟨⟨a.1,a.2.1⟩,a.2.2⟩
    | prove g =>
      cases w with
      | leaf => contradiction
      | node u v =>
        rw [prove_step] at h
        split at h
        · contradiction
        next c i => exact good_expand (List.mem_of_getElem? i) (k _ _ (Signal.resume.inj h))

theorem stack_sound {l : List Task} {w : QuotedTree}
    (h : (loop s).Accepts (state l w)) : Good s l := by
  generalize e : state l w = z at h
  induction h generalizing l w with
  | stop a => exact end_step (e.symm ▸ a)
  | more a _ ih => exact back_step (e.symm ▸ a) (fun _ _ i => ih i)

theorem sound {g w : QuotedTree} (h : (checker s).Accepts (.node g w)) : Derives s g :=
  (good_cons.mp (stack_sound (s := s) (l := [.prove g]) (w := w) h)).1

end Horn

/-! ## One finite program presents the least model of any tree Horn theory -/

namespace Horn
variable {s : Theory}

theorem compare {l : List Task} {w : QuotedTree} (x : QuotedTree)
    (h : (loop s).Accepts (state l w)) :
    (loop s).Accepts (state (.same x x :: l) w) := by
  induction x generalizing l with
  | leaf => exact .more (equal_leaf ..) h
  | node a b i j => exact .more (equal_nodes ..) (i (j h))

def Solves (s : Theory) (g : QuotedTree) :=
  ∀ l w, (loop s).Accepts (state l w) →
    ∃ u, (loop s).Accepts (state (.prove g :: l) u)

theorem solve_list {x : QuotedTree} {r : List Reg}
    (i : ∀ a ∈ r, Solves s (Reg.get x a)) (l : List Task) (w : QuotedTree)
    (h : (loop s).Accepts (state l w)) :
    ∃ u, (loop s).Accepts (state ((r.map fun a => Task.prove (Reg.get x a)) ++ l) u) := by
  induction r with
  | nil => exact ⟨_,h⟩
  | cons a r ih =>
    obtain ⟨u,k⟩ := ih (fun b m => i b (.tail _ m))
    exact i a (.head _) _ u k

theorem solves {g : QuotedTree} (d : Derives s g) : Solves s g := by
  induction d with
  | @fire c m x _ i =>
    intro l w h
    obtain ⟨u,k⟩ := solve_list i l w h
    obtain ⟨n,e⟩ := List.mem_iff_getElem?.mp m
    refine ⟨push n x u,.more ?_ (compare (Reg.get x c.output) k)⟩
    rw [push,prove_step,left,number_nat,e]
    rfl

theorem complete (s : Theory) (g : QuotedTree) :
    (∃ w, (checker s).Accepts (.node g w)) ↔ Derives s g := by
  constructor
  · rintro ⟨w,h⟩
    exact sound h
  intro h
  exact solves h [] .leaf (.stop rfl)

def db (s : Theory) := Archive.forget (Archive.index (checker s).program)

theorem model (s : Theory) : embed (val (db s)) = row (Derives s) := by
  rw [db,Archive.forget_value,Archive.exact_index (Archive.machine _),Archive.erase_row]
  exact (same ..).mpr (complete s)

variable {b : Bundle} (i : Head.rules ⊆ b) (j : Certified b)
include i j

theorem reflect (s : Theory) (g : QuotedTree) :
    Proves b (.nle (ExprQuotient.matchTerm g ▹ db s) BOT) ↔ Derives s g :=
  derive_member i j g (model s)

theorem proof_search (s : Theory) (g : QuotedTree) :
    Proves b (.nle (search (checker s).check ▹ Term.quoteTree g) BOT) ↔ Derives s g :=
  ((checker s).prove i j g).trans (complete s g)

end Horn

/-! ## Direct evaluation of proof streams without executing individual comparison steps -/

namespace Horn

/-- The same proof stream as the machine, with structural equality performed in one step. -/
def verify (s : Theory) : List QuotedTree → QuotedTree → Bool
  | [], .leaf => true
  | [], .node .. | _ :: _, .leaf => false
  | g :: l, .node u w =>
    match s[number (left u)]? with
    | none => false
    | some c =>
      let x := right u
      decide (g = Reg.get x c.output) &&
        verify s (c.inputs.map (Reg.get x) ++ l) w

variable {s : Theory} {l : List Task} {w : QuotedTree}

theorem resume_iff {x y : QuotedTree} (h : Block.step x (loop s) = .resume y) :
    (loop s).Accepts x ↔ (loop s).Accepts y := by
  refine ⟨fun d => ?_,.more h⟩
  cases d with
  | stop e => rw [h] at e; contradiction
  | more e k => rw [h] at e; cases e; exact k

theorem reject {x : QuotedTree} (h : Block.step x (loop s) = .reject) :
    ¬ (loop s).Accepts x := by
  intro d
  cases d <;> replace h := h.symm <;> grind

theorem compare_iff (x y : QuotedTree) :
    (loop s).Accepts (state (.same x y :: l) w) ↔ x = y ∧ (loop s).Accepts (state l w) := by
  refine ⟨fun d => ?_,by rintro ⟨rfl,h⟩; exact compare _ h⟩
  have e : x = y := (good_cons.mp (stack_sound d)).1
  subst y
  refine ⟨rfl,?_⟩
  induction x generalizing l with
  | leaf => exact (resume_iff (equal_leaf ..)).mp d
  | node a b i j => exact j (i ((resume_iff (equal_nodes ..)).mp d))

theorem verify_iff (s : Theory) (g : List QuotedTree) (w : QuotedTree) :
    verify s g w = true ↔ (loop s).Accepts (state (g.map Task.prove) w) := by
  induction w generalizing g with
  | leaf =>
    cases g with
    | nil => exact iff_of_true rfl (.stop rfl)
    | cons => exact iff_of_false (fun e => nomatch e) (reject rfl)
  | node u w _ ih =>
    cases g with
    | nil => exact iff_of_false (fun e => nomatch e) (reject rfl)
    | cons a g =>
      have z := prove_step s a u w (g.map Task.prove)
      rw [verify,List.map_cons]
      cases h : s[number (left u)]? with
      | none => rw [h] at z; exact iff_of_false (fun e => nomatch e) (reject z)
      | some c =>
        rw [h] at z
        simp only [Bool.and_eq_true,decide_eq_true_eq,ih,resume_iff z,expand,List.cons_append,compare_iff,
          List.map_append,List.map_map,requests,Function.comp_def]

theorem checked (s : Theory) (g w : QuotedTree) :
    verify s [g] w = true ↔ (checker s).Accepts (.node g w) :=
  verify_iff s [g] w

end Horn

end Hstar.KernelRun
