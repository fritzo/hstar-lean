module

public import Hstar.Oracle.BoardShortcut
public import Hstar.Oracle.ComplementTerms

/-! # A positive Horn rule for eliminating a single strict complement

A rule can use a relation in its premise. Taking the intersection of
all relations closed under the rules permits arbitrary interleaving.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Board
open Reflection.Finite Spelling DataTerms
open Formal (second)

variable {a : Alphabet}
local notation "U" => Program a

/-- Closure under the original clauses and the compact order shortcuts. -/
structure Closed (r : U → U → Prop) : Prop where
  base : ∀ {x y}, Fast x y → r x y
  close : ∀ {x y}, Closure r x y → r x y

theorem model_closed (h : a.Valid) : Closed (View (Finite.Implies h)) :=
  ⟨fast_sound h,Closure.read h (Finite.rules h) (fun b => b)⟩

/-- The least closed relation satisfying an additional rule family. -/
def WithRules (policy : (U → U → Prop) → Prop) (x y : U) :=
  ∀ r, Closed r → policy r → r x y

variable {policy : (Program a → Program a → Prop) → Prop} {x y : Program a}

theorem with_base (b : Fast x y) : WithRules policy x y :=
  fun _ c _ => c.base b

theorem Closure.bind {r s : Program a → Program a → Prop}
    (f : ∀ {u v}, r u v → Closure s u v) (d : Closure r x y) : Closure s x y := by
  induction d with
  | refl p g => exact .refl p g
  | trans _ _ i j => exact .trans i j
  | pull p q _ z i => exact .pull p q i z
  | left p q c => exact .left p q c
  | right p q c => exact .right p q c
  | pair p q t c _ _ i j => exact .pair p q t c i j
  | intro p g c _ i => exact .intro p g c i
  | elim p g c _ i => exact .elim p g c i
  | equation z => exact .equation z
  | identity p z => exact .identity p z
  | replace p c => exact .replace p c
  | seed => exact .seed
  | next => exact .next
  | cases p q c b _ _ i j => exact .cases p q c b i j
  | given h => exact f h
  | collect p q b _ i => exact .collect p q b i

theorem Closure.map {r s : Program a → Program a → Prop}
    (f : ∀ {u v}, r u v → s u v) (d : Closure r x y) : Closure s x y :=
  d.bind fun h => .given (f h)

theorem with_closed : Closed (WithRules policy) :=
  ⟨with_base,fun d r c b => c.close (d.map fun h => h r c b)⟩

theorem with_sound (h : a.Valid) (s : policy (View (Finite.Implies h)))
    (d : WithRules policy x y) : View (Finite.Implies h) x y :=
  d _ (model_closed h) s

/-- One additional clause. It needs no computation on ranks and
introduces no variables in the conclusion. -/
def Discard (a : Alphabet) (r : Program a → Program a → Prop) :=
  ∀ (f : Term) (q : Entry a), q.Good →
    r (address a (Complement.request a.orbitTerm f)) (q.pull (code a second)).key →
    r (address a Raw.unit) q.key

abbrev Plus (x y : U) := WithRules (Discard a) x y

theorem discard_sound (h : a.Valid) : Discard a (View (Finite.Implies h)) := by
  intro f q g d
  obtain ⟨q,rfl⟩ := Entry.read g
  unfold address at *
  rw [Raw.key_eq,send_pull] at d
  rw [Raw.key_eq]
  have he : Generation.Enumerates (Data (value a.z) (value a.s)) (value a.orbitTerm) := by
    rw [value_orbit]
    exact Generation.orbit_enumerates _ _
  apply view (r := Finite.Implies h)
  intro p _
  obtain ⟨w,hw⟩ := Complement.witness h he h.toSplits.selectable f p
  have k := d.read h _ hw
  rwa [pull_at,run_code,Merge.value_second,Shallow.Basis.tl_pair] at k

theorem plus_sound (h : a.Valid) (d : Plus x y) : View (Finite.Implies h) x y :=
  with_sound h (discard_sound h) d

theorem plus_discard : Discard a (Plus (a := a)) :=
  fun f q g d r c b => b f q g (d r c b)

theorem drop (f : Term) (q : Raw)
    (d : Plus (address a (Complement.request a.orbitTerm f)) (address a (q.pull second))) :
    Plus (address a Raw.unit) (address a q) := by
  intro r c b
  have i := d r c b
  unfold address at *
  rw [Raw.key_eq a (q.pull second),Raw.pull_eq,← send_pull] at i
  rw [Raw.key_eq a q]
  exact b f _ (good _) i

open Power (Ctx Pred)

theorem plus_full (a : Alphabet) {Γ : Ctx} {p : Pred Γ} (d : Power.Deriv .full p) :
    Plus (address a (env (Raw.data a) Γ)) (address a (query a (Raw.data a) p)) :=
  with_base (fast_full a d)

end Hstar.Observation.Completion.Reflection.Board
