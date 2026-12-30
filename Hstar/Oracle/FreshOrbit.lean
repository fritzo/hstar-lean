module

public import Hstar.Oracle.FreshTotal
public import Hstar.Oracle.SumPrograms
import Hstar.Oracle.CompletedOrder

/-! # Guard, cases and predecessor for a split presentation

The guard comes from enumeration. Predecessor takes a predicate as
input and returns the empty demand on the seed. Its totality is a
single comparison, equivalent to totality at the data projection.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Small
open Shallow Generation DataPrograms
open Shallow.Basis (concrete hd_pair tl_pair push_at)
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)
local notation "C" => embed (Algebra.denote Term.c)
local notation "K" => embed (Algebra.denote Term.k)

def domain (e : Completion) :=
  existsArg (Query.eq (comp (app C (guard e)) hd) (comp box tl))

theorem domain_at {D : Completion → Prop} {e : Completion} (he : Enumerates D e)
    (hs : Selectable D) (x : Completion) : (domain e).Accepts x ↔ D x := by
  simp only [domain,exists_at,Query.eq_at,comp_apply,hd_pair,tl_pair]
  exact select_box_iff he hs x

def previous (k : Completion) := comp (Orbit.shift k) (app dispatch BOT)

theorem previous_at (k p x : Completion) :
    app (app (previous k) p) x = app (Splits.inspect k BOT p) x := by
  rw [previous,comp_apply,Orbit.shift_at,dispatch_at,Splits.inspect,comp_apply]

def start (z : Completion) := concrete.plug (app K z)
def advance (s : Completion) := concrete.push (comp s hd) tl

def extend (d p : Query) := (d.pull hd).meet (p.pull tl)

/-- Exhaustiveness has two premises and no inductive hypothesis. -/
def Cases (r : Query → Query → Prop) (d : Query) (z s : Completion) :=
  ∀ p q : Query, r p (q.pull (start z)) → r (extend d p) (q.pull (advance s)) → r p (bound d q)

structure Constructors (r : Query → Query → Prop) (d : Query) (z s : Completion) : Prop where
  seed : r unit (d.pull (app K z))
  next : r d (d.pull s)
  cases : Cases r d z s

variable {z s k : Completion} {d : Query}

theorem orbit_domain (h : Splits z s k) (x : Completion) :
    (domain (orbit z s)).Accepts x ↔ Data z s x :=
  domain_at (orbit_enumerates z s) h.selectable x

theorem constructors_model (h : Splits z s k) : Constructors Implies (domain (orbit z s)) z s where
  seed x _ := by rw [Query.pull_at,k_apply,orbit_domain h]; exact ⟨0,rfl⟩
  next x hx := by
    rw [Query.pull_at,orbit_domain h]
    exact ((orbit_domain h _).mp hx).next
  cases p q first rest e he := by
    rw [bound_at]
    intro x hx
    obtain ⟨n,rfl⟩ := (orbit_domain h x).mp hx
    cases n with
    | zero =>
      have a := first _ he
      rw [Query.pull_at,start,Shallow.Basis.plug,push_at,k_apply,
        show concrete.i = I from rfl,identity_apply] at a
      exact a
    | succ n =>
      have a := rest (pair (run z s n) e) (by
        rw [extend,Query.meet_at,Query.pull_at,Query.pull_at,hd_pair,tl_pair,orbit_domain h]
        exact ⟨⟨n,rfl⟩,he⟩)
      rw [Query.pull_at,advance,push_at,comp_apply,hd_pair,tl_pair] at a
      exact a

theorem previous_respects (h : Splits z s k) :
    Respects (iterates h).space (previous k) := by
  intro p q e
  ext n
  change app (app (previous k) p) (run z s n) = BOT ↔
    app (app (previous k) q) (run z s n) = BOT
  rw [previous_at,previous_at]
  cases n with
  | zero => rw [run,h.inspect_seed,h.inspect_seed]
  | succ n =>
    rw [run,h.inspect_next,h.inspect_next]
    exact Set.ext_iff.mp e n

theorem previous_total (h : Splits z s k) :
    Total Implies (domain (orbit z s)) (previous k) := by
  rw [total_at]
  intro p closed x hx
  obtain ⟨n,rfl⟩ := (orbit_domain h x).mp hx
  clear hx
  induction n with
  | zero =>
    apply closed _ ((orbit_domain h _).mpr ⟨0,rfl⟩)
    rw [previous_at,run,h.inspect_seed]
  | succ n ih =>
    apply closed _ ((orbit_domain h _).mpr ⟨n+1,rfl⟩)
    rw [previous_at,run,h.inspect_next]
    exact ih

theorem previous_projection (h : Splits z s k) :
    (iterates h).space.projection.Total (previous k) :=
  (total_iff (X := (iterates h).space) (d := domain (orbit z s))
    (fun x => orbit_domain h x) (previous_respects h)).mp (previous_total h)

end Hstar.Observation.Completion.Reflection.Small
