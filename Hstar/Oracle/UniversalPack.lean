module

import Hstar.Oracle.FlatRelated
public import Hstar.Oracle.DiagonalPrinciple
public import Hstar.Oracle.FlatValidity
import Hstar.Oracle.UniversalModel

/-! # Packing the three diagonal obligations into one unary fact
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Universal
open LocalData (Syntax term tags)
open Reflection.Finite (Alphabet)
variable {a : Alphabet}
local notation "U" => Syntax a
local notation "V" => Bare (Syntax a)
local notation "T" => term a
local notation "B" => Sequent.basis (Syntax a)
local notation "hd" => Shallow.Basis.hd B
local notation "tl" => Shallow.Basis.tl B
local notation "comp" => Shallow.Basis.dot B
local notation "Q" => Cell (Bare (Syntax a))
local notation "Y" => T Term.leastFixedPoint
open LocalData (evaluate evaluateDot evaluateBin tags_valid)
open Shallow.Basis (concrete hd_pair tl_pair bin_at)
variable (h : a.OrbitValid)
local notation "ev" => evaluate h

def Packed (a : Alphabet) (r : Syntax a → Syntax a → Prop) (d t : Syntax a) :=
  let b := basis (Syntax a)
  let row := b.push (b.dot d b.tl) (b.dot d b.hd)
  let z := b.ap b.k b.bot
  let u := b.bin t b.tl b.hd
  let f x := b.bin (term a .b) u (b.dot b.ci x)
  let diag := b.atom (b.sub t b.i) (b.ap b.k b.i)
  let strict := b.atom (b.sub u z) z
  let leibniz := b.atom (f b.tl) (f b.hd)
  r row (b.push (b.dot diag b.tl) (b.push strict leibniz))

variable {r : Syntax a → Syntax a → Prop} {d t : Syntax a}

theorem packed_iff (l : Rules r) (i : r d d) :
    Packed a r d t ↔ Checks a r d t := by
  let z := (B).ap (B).k (B).bot
  let u := (B).bin t tl hd
  let f x := (B).bin (T .b) u (comp (B).ci x)
  let diag := (B).atom ((B).sub t (B).i) ((B).ap (B).k (B).i)
  let strict := (B).atom ((B).sub u z) z
  let both := (B).atom (f tl) (f hd)
  have j : r (comp diag tl) (comp diag tl) := l.pull (l.test _ _) _
  have k : r strict strict := l.test _ _
  have m : r both both := l.test _ _
  have n := l.meet (l.left k m) (l.right k m)
  constructor
  · intro p
    have a := l.trans p (l.left j n)
    have b := l.trans p (l.right j n)
    have v := l.pull a ((B).push (B).i (B).i)
    rw [(B).push_dot,(B).assoc,(B).assoc,(B).assoc,(B).tl_push,(B).hd_push,
      (B).right,(B).right] at v
    exact ⟨l.trans (l.meet i i) v,l.trans b (l.left k m),l.trans b (l.right k m)⟩
  rintro ⟨x,y,w⟩
  exact l.meet (l.trans (l.left (l.pull i tl) (l.pull i hd)) (l.pull x tl)) (l.meet y w)

theorem packed_valid (p : Packed a (valid h) d t) : Checks a (valid h) d t := by
  have v := p.1
  rw [evaluate_push,form_push_iff,evaluateDot,evaluateDot,eval_tl,eval_hd] at v
  exact (packed_iff (sound_rules h) (form_tl_iff.mp v.1).refl).mp p

structure Core (a : Alphabet) (r : Syntax a → Syntax a → Prop) : Prop
    extends Rules r where
  sets : ∀ d t, Packed a r d t → Collect r d (member a boxed)
  fixed : FixRespect.Plain (basis (Syntax a)) r (term a .leastFixedPoint)

theorem model : Core a (valid h) :=
  ⟨sound_rules h,fun _ _ i => general_sets h _ _ (packed_valid h i),sound_fixed h⟩

open Delta (alphabet Program)
theorem recover {u : Program → Program → Prop} (c : Core alphabet u) :
    Theory alphabet boxed u := by
  have i : u (data alphabet) (data alphabet) := c.test _ _
  have j := (packed_iff c.toRules i).mpr (General.checks c.toRules c.fixed)
  exact ⟨c.toRules,c.sets _ _ j,c.fixed⟩

end Universal

end Flat

end Hstar.Observation.Completion.Reflection
