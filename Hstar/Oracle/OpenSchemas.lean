module

public import Hstar.Oracle.OpenBook
public import Hstar.Oracle.PowerArithmetic
import Hstar.Oracle.OpenTranslate

/-! # Compiling Horn rules to ground schemas and two unary-predicate rules -/

@[expose] public section
namespace Hstar.Observation.Completion.Cut.Ground

open Frame
variable {U : Type} (m : Frame U)

/-- A conclusion and a pending premise use different tags. -/
def done (x : U) := m.pair (m.lit .mul) x
def need (x r : U) := m.pair (m.lit .cast) (m.pair x r)

def packet (xs : List U) (v : U) := xs.foldr (need m) (done m v)

def Clause.pack (c : Clause U) := packet m c.inputs c.output

/-- Each schema is applied to one packed argument. -/
structure Library where
  call : U → U → U
  const : U → U
  seed : Label → U
  reduce : ∀ l z, call (seed l) z = (rule m (m.hd z) (m.tl z) l).pack m

namespace Library
variable {m} (s : Library m) (p : U → Prop)

structure Closed : Prop where
  start : ∀ l, p (s.seed l)
  specialize : ∀ f x, p f → p (s.const (s.call f x))
  discharge : ∀ x r, p (s.const (done m x)) → p (s.const (need m x r)) → p (s.const r)

def accepts (x : U) := p (s.const (done m x))

theorem Closed.consume {s : Library m} {p : U → Prop} (h : s.Closed p)
    {xs : List U} {v : U} (d : p (s.const (packet m xs v)))
    (inputs : ∀ a ∈ xs, s.accepts p a) : s.accepts p v := by
  induction xs with
  | nil => exact d
  | cons a l ih =>
    apply ih (h.discharge _ _ (inputs a (by simp)) d)
    exact fun b hb => inputs b (List.mem_cons_of_mem _ hb)

theorem Closed.expand {s : Library m} {p : U → Prop} (h : s.Closed p) :
    m.Rules (s.accepts p) := by
  apply (rules_iff _ _).mpr
  intro l x y
  have d := h.specialize _ (m.pair x y) (h.start l)
  rw [s.reduce, m.hd_pair, m.tl_pair] at d
  exact fun inputs => h.consume d inputs

/-- The auxiliary predicate is used only to verify the two rules. -/
def valid (db : U → Prop) (z : U) :=
  ∃ c : Clause U, c.pack m = z ∧ c.valid db

structure Separated (m : Frame U) : Prop where
  distinct : m.lit .mul ≠ m.lit .cast

theorem packet_injective (sep : Separated m) {c d : Clause U} (h : c.pack m = d.pack m) :
    c = d := by
  have inj {x y a b : U} (he : m.pair x y = m.pair a b) : x = a ∧ y = b := by
    have hl := congrArg m.hd he
    have hr := congrArg m.tl he
    rw [m.hd_pair, m.hd_pair] at hl
    rw [m.tl_pair, m.tl_pair] at hr
    exact ⟨hl,hr⟩
  obtain ⟨xs,x⟩ := c
  obtain ⟨ys,y⟩ := d
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rw [show x = y from (inj h).2]
    | cons => exact False.elim (sep.distinct (inj h).1)
  | cons a xs ih =>
    cases ys with
    | nil => exact False.elim (sep.distinct (inj h.symm).1)
    | cons b ys =>
      have e : a = b ∧ packet m xs x = packet m ys y := inj (inj h).2
      cases ih ys e.2
      rw [e.1]

theorem valid_pack (sep : Separated m) (db : U → Prop) (c : Clause U) :
    valid (m := m) db (c.pack m) ↔ c.valid db := by
  refine ⟨?_,fun h => ⟨c,rfl,h⟩⟩
  rintro ⟨d,he,hd⟩
  exact packet_injective sep he ▸ hd

def universal (db : U → Prop) (f : U) := ∀ x, valid (m := m) db (s.call f x)

theorem universal_const (hc : ∀ x y, s.call (s.const x) y = x) (db : U → Prop) (z : U) :
    s.universal db (s.const z) ↔ valid (m := m) db z := by
  simp only [universal, hc]
  exact ⟨fun h => h m.first,fun h _ => h⟩

theorem valid_discharge (sep : Separated m) {db : U → Prop} {x r : U}
    (hx : valid (m := m) db (done m x)) (hr : valid (m := m) db (need m x r)) :
    valid (m := m) db r := by
  have hit := (valid_pack sep db ⟨[],x⟩).mp hx (by simp)
  obtain ⟨⟨xs,v⟩,he,hv⟩ := hr
  cases xs with
  | nil =>
    have hh := congrArg m.hd he
    change m.hd (done m v) = m.hd (need m x r) at hh
    rw [done, need, m.hd_pair, m.hd_pair] at hh
    exact False.elim (sep.distinct hh)
  | cons a xs =>
    have hh := congrArg m.tl he
    change m.tl (need m a (packet m xs v)) = m.tl (need m x r) at hh
    rw [need, need, m.tl_pair, m.tl_pair] at hh
    have hl := congrArg m.hd hh
    have ht := congrArg m.tl hh
    rw [m.hd_pair, m.hd_pair] at hl
    rw [m.tl_pair, m.tl_pair] at ht
    subst a
    refine ⟨⟨xs,v⟩,ht,fun hs => hv ?_⟩
    exact List.forall_mem_cons.mpr ⟨hit,hs⟩

theorem universal_closed (sep : Separated m) (hc : ∀ x y, s.call (s.const x) y = x)
    {db : U → Prop} (h : m.Rules db) : s.Closed (s.universal db) := by
  constructor
  · intro l x
    rw [s.reduce, valid_pack sep]
    exact (rules_iff _ _).mp h _ _ _
  · exact fun f x hf => (s.universal_const hc _ _).mpr (hf x)
  intro x r hx hr
  rw [s.universal_const hc] at hx hr ⊢
  exact valid_discharge sep hx hr

end Library
end Hstar.Observation.Completion.Cut.Ground

namespace Hstar.Power
open Observation Completion Cut Ground

theorem schema_translation {U : Type} {m : Frame U} {s : Library m}
    {p : U → Prop} (h : s.Closed p) {q : Pred []} (d : Deriv .full q) :
    s.accepts p (Ground.seq m m.empty m.unit (m.enc (lower q))) :=
  open_translation _ _ h.expand d

end Hstar.Power
