module

public import Hstar.Oracle.FlatCollect

/-! # Collection restricts to a smaller formed guard
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Steps
variable {U : Type} [Frame U] {r : U → U → Prop} (c : Steps r)
local notation "B" => basis U
local notation "hd" => Shallow.Basis.hd B
local notation "tl" => Shallow.Basis.tl B
local notation "comp" => Shallow.Basis.dot B
local notation "conj" => Shallow.Basis.push B
local notation "deny" => Shallow.Basis.all B
local notation "pack" => repack U
variable {x y u v : U}
include c

theorem pair_ok (i : r x x) (j : r y y) : r (conj x y) (conj x y) :=
  c.meet (c.left i j) (c.right i j)

theorem antitone (i : r x x) (j : r y y) (h : r x y) : r (deny y) (deny x) := by
  apply (c.freshOn (c.form j) i).mpr
  have k := c.pull (c.form j) tl
  have l := c.pull i pack
  exact c.trans (c.meet (c.left k l) (c.trans (c.right k l) (c.pull h pack)))
    ((c.freshOn (c.form j) j).mp (c.form j))

theorem negative_ok (i : r x x) : r (negative x) (negative x) :=
  c.form (c.pull i tl)

theorem implies_ok (i : r x x) (j : r y y) : r (implies x y) (implies x y) :=
  c.negative_ok (c.pair_ok i (c.negative_ok j))

theorem collect_smaller (i : r x x) (j : r y y) (m : r u u) (h : r x y)
    (a : Collect r y u) : Collect r x u := by
  intro q e
  let w := comp q ((B).lift tl)
  let t := conj (implies u w) (implies w u)
  let f p := conj (comp p hd) (negative t)
  have z := c.pull e ((B).lift tl)
  have b : r (negative t) (negative t) :=
    c.negative_ok (c.pair_ok (c.implies_ok m z) (c.implies_ok z m))
  have d : r (f x) (f y) :=
    c.meet (c.trans (c.left (c.pull i hd) b) (c.pull h hd)) (c.right (c.pull i hd) b)
  have n : r (f x) (f x) := c.pair_ok (c.pull i hd) b
  have o : r (f y) (f y) := c.pair_ok (c.pull j hd) b
  have flip {p q : U} (k : r p p) (l : r q q) (g : r p q) : r (negative q) (negative p) :=
    c.antitone (c.pull k tl) (c.pull l tl) (c.pull g tl)
  have l := c.negative_ok n
  have k := c.negative_ok o
  have s := flip k l (flip n o d)
  have r1 := c.negative_ok l
  have r2 := c.negative_ok k
  exact c.trans (c.antitone (c.form r2) (c.form r1) (c.antitone r1 r2 s)) (a q e)

end Steps

theorem Rules.collect_smaller {U : Type} [Frame U] {r : U → U → Prop} (c : Rules r) {x y u : U}
    (i : r x x) (j : r y y) (m : r u u) (h : r x y)
    (a : Collect r y u) : Collect r x u :=
  c.toSteps.collect_smaller i j m h a

end Flat

end Hstar.Observation.Completion.Reflection
