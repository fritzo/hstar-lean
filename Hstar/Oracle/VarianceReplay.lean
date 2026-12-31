module

public import Hstar.Oracle.Variance

/-! # Replaying fold fusion without any logical predicates -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Work.Variance
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "B" => Term.b
local notation "C" => Term.c
variable {s : Bundle} {x y f g h : Term}

variable (i : laws ⊆ s)

theorem comp {a b : Term} (p : Proves s (.eq a b)) (q : Proves s (.eq f g)) :
    Proves s (.eq (a ◆ f) (b ◆ g)) := .ap (.ap (.refl B) p) q

theorem pre_eq (p : Proves s (.eq f g)) : Proves s (.eq (pre f) (pre g)) :=
  .ap (.refl _) p

theorem post_eq (p : Proves s (.eq f g)) : Proves s (.eq (post f) (post g)) :=
  .ap (.refl _) p

theorem slot_eq (n : Nat) (p : Proves s (.eq f g)) :
    Proves s (.eq (slot n f) (slot n g)) := by
  induction n with
  | zero => exact pre_eq p
  | succ _ ih => exact post_eq ih

include i
theorem pre_id : Proves s (.eq (pre I) I) :=
  .fire (i (.head _)) (fun _ => I) (by intro p e; cases e)

theorem post_id : Proves s (.eq (post I) I) :=
  .fire (i (.tail _ (.head _))) (fun _ => I) (by intro p e; cases e)

theorem pre_comp (f g : Term) : Proves s (.eq (pre f ◆ pre g) (pre (g ◆ f))) :=
  .fire (i (.tail _ (.tail _ (.head _)))) (fun | 0 => f | _ => g) (by intro p e; cases e)

theorem post_comp (f g : Term) : Proves s (.eq (post f ◆ post g) (post (f ◆ g))) :=
  .fire (i (.tail _ (.tail _ (.tail _ (.head _))))) (fun | 0 => f | _ => g)
    (by intro p e; cases e)

theorem commute (f g : Term) : Proves s (.eq (post f ◆ pre g) (pre g ◆ post f)) :=
  .fire (i (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (fun | 0 => f | _ => g)
    (by intro p e; cases e)

theorem involution : Proves s (.eq (C ◆ C) I) :=
  .fire (i (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (fun _ => I)
    (by intro p e; cases e)

theorem ignore (f : Term) : Proves s (.eq (pre f ◆ K) K) :=
  .fire (i (List.mem_append_right (laws.take 6) (List.Mem.head []))) (fun _ => f)
    (by intro p e; cases e)

theorem slot_id (n : Nat) : Proves s (.eq (slot n I) I) := by
  induction n with
  | zero => exact pre_id i
  | succ _ ih => exact .trans (post_eq ih) (post_id i)

theorem slot_comp (n : Nat) (f g : Term) :
    Proves s (.eq (slot n f ◆ slot n g) (slot n (g ◆ f))) := by
  induction n with
  | zero => exact pre_comp i f g
  | succ _ ih => exact .trans (post_comp i _ _) (post_eq ih)

theorem independent {m n : Nat} (l : m < n) (f g : Term) :
    Proves s (.eq (slot n f ◆ slot m g) (slot m g ◆ slot n f)) := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => exact (Nat.lt_irrefl _ l).elim
    | succ _ => exact commute i _ _
  | succ m ih =>
    cases n with
    | zero => exact (Nat.not_lt_zero _ l).elim
    | succ n =>
      exact .trans (post_comp i _ _) (.trans (post_eq (ih (Nat.lt_of_succ_lt_succ l)))
        (.symm (post_comp i _ _)))

def map (f : Term) := slot 1 (pre f)
def length := slot 1 K
def mirror := slot 1 C

theorem map_id : Proves s (.eq (map I) I) :=
  .trans (slot_eq 1 (pre_id i)) (slot_id i 1)

theorem map_comp (f g : Term) : Proves s (.eq (map f ◆ map g) (map (f ◆ g))) :=
  .trans (slot_comp i 1 _ _) (slot_eq 1 (pre_comp i g f))

theorem length_map (f : Term) : Proves s (.eq (length ◆ map f) length) :=
  .trans (slot_comp i 1 _ _) (slot_eq 1 (ignore i f))

theorem mirror_mirror : Proves s (.eq (mirror ◆ mirror) I) :=
  .trans (slot_comp i 1 _ _) (.trans (slot_eq 1 (involution i)) (slot_id i 1))

end Hstar.Observation.Completion.Reflection.Work.Variance
