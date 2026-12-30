module

public import Hstar.Oracle.UnaryClosure

/-! # Every unary consequence decodes, including facts with no level checks
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Board.Unary
open Reflection.Finite Sequent
variable {a : Alphabet}
local notation "U" => Program a
local notation "Q" => Cell (Program a)
local notation "P" => tuple (a := a)

variable {p q v : Entry a} {x : Program a} {r : Cell (Program a) → Cell (Program a) → Prop}

theorem inputs (h : a.Valid) (b : Product P p q v) : p.Good ∧ q.Good := by
  obtain ⟨_,_,_,_,_,g,_⟩ := b
  obtain ⟨m,n,e,_⟩ := (read (faithful a) (Grid.unpack (faithful a) g)).read h
  have i := (tuple_eq ..).mp e
  rw [Entry.Good,Entry.Good,i.1,i.2]
  exact ⟨level a m,level a n⟩

theorem checkInput (h : a.Valid) (b : Check P p q v) : q.Good := by
  obtain ⟨_,_,_,⟨_,g,_⟩,_⟩ := b
  exact (inputs h g).1

theorem entryKey : Function.Injective (Entry.key (a := a)) := by
  rintro ⟨m,x⟩ ⟨n,y⟩ e
  obtain ⟨rfl,rfl⟩ := (tuple_eq m x n y).mp e
  rfl

theorem productRead (h : a.Valid) {u w : Q} (b : Product P (send u) (send w) v) :
    v = send (u.meet w) :=
  (conj_iff h _ _ _).mp ((Table.product_iff h _ _ _).mp
    ((product_iff (faithful a) _ _ _).mp b))

theorem checkRead (h : a.Valid) {d u : Q} (b : Check P (send d) (send u) v) :
    v = send (agreement d u) :=
  (agree_iff h _ _ _).mp ((Table.check_iff h _ _ _).mp
    ((check_iff (faithful a) _ _ _).mp b))

def Decodes (r : Q → Q → Prop) (x : U) := ∃ p q : Q, x = key p q ∧ r p q

theorem decoded {p q : Q} (d : r p q) : Decodes r (key p q) := ⟨_,_,rfl,d⟩

theorem Decodes.get (h : a.Valid) {p q : Q} (d : Decodes r (key p q)) : r p q := by
  obtain ⟨u,v,e,w⟩ := d
  obtain ⟨l,k⟩ := (tuple_eq ..).mp e
  rwa [key_injective h l,key_injective h k]

variable {n : ℕ} {t : Theory a n}

structure Models (t : Theory a n) (r : Q → Q → Prop) : Prop extends Logic r where
  collect : Collection r t.guard
  valid : ∀ i, r (t.facts i).1 (t.facts i).2

/-- Closure also applies to semantic facts learned outside the deductive core. -/
theorem Models.closed (h : a.Valid) (m : Models t r) : Closed t (Decodes r) where
  refl p g := by
    obtain ⟨p,rfl⟩ := Entry.read ((Table.marked_iff h _).mp ((marked_iff (faithful a) _).mp g))
    exact decoded (r := r) (m.refl p)
  trans i j := by
    obtain ⟨p,q,e,b⟩ := i
    obtain ⟨u,v,f,c⟩ := j
    obtain ⟨rfl,rfl⟩ := (tuple_eq ..).mp e
    obtain ⟨g,rfl⟩ := (tuple_eq ..).mp f
    obtain rfl := key_injective h g
    exact decoded (r := r) (m.trans b c)
  pull i y := by
    obtain ⟨p,q,e,b⟩ := i
    obtain ⟨l,k⟩ := (tuple_eq ..).mp e
    obtain rfl := entryKey l
    obtain rfl := entryKey k
    exact decoded (r := r) (m.pull b y)
  left c := by
    obtain ⟨p,rfl⟩ := Entry.read (inputs h c).1
    obtain ⟨q,rfl⟩ := Entry.read (inputs h c).2
    obtain rfl := productRead h c
    exact decoded (r := r) (m.left p q)
  right c := by
    obtain ⟨p,rfl⟩ := Entry.read (inputs h c).1
    obtain ⟨q,rfl⟩ := Entry.read (inputs h c).2
    obtain rfl := productRead h c
    exact decoded (r := r) (m.right p q)
  pair c i j := by
    obtain ⟨p,q,e,b⟩ := i
    obtain ⟨l,k⟩ := (tuple_eq ..).mp e
    obtain rfl := entryKey l
    obtain rfl := entryKey k
    obtain ⟨u,rfl⟩ := Entry.read (inputs h c).2
    obtain rfl := productRead h c
    exact decoded (r := r) (m.pair b (j.get (p := p) (q := u) h))
  intro {p v l y} c i := by
    have g : p.Good := (inputs h c).1
    have f : Level l := (inputs h c).2
    obtain ⟨p,rfl⟩ := Entry.read g
    obtain ⟨l,rfl⟩ := f.read
    rw [send_pull,demand_at] at c
    obtain rfl := productRead h c
    exact decoded (r := r) ((m.fresh p l y).mpr (i.get (p := (p.pull (Sequent.basis (Program a)).tl).meet (challenge l y))
      (q := absurdQ (Program a)) h))
  elim {p v l y} c i := by
    have g : p.Good := (inputs h c).1
    have f : Level l := (inputs h c).2
    obtain ⟨p,rfl⟩ := Entry.read g
    obtain ⟨l,rfl⟩ := f.read
    rw [send_pull,demand_at] at c
    obtain rfl := productRead h c
    rw [succ_at] at i
    exact decoded (r := r) ((m.fresh p l y).mp (i.get (p := p) (q := ⟨l+1,y⟩) h))
  equation x := decoded (r := r) (m.equation x)
  identity := by
    exact decoded (r := r) (m.identity (absurdQ (Program a)).neg (Sequent.basis (Program a)).i)
  replace {p v} c := by
    have g : p.Good := (inputs h c).2
    obtain ⟨p,rfl⟩ := Entry.read g
    rw [send_pull] at c
    obtain rfl := productRead h c
    exact decoded (r := r) (m.replace p)
  collect c := by
    obtain ⟨q,rfl⟩ := Entry.read (checkInput h c)
    obtain rfl := checkRead h c
    rw [denial_eq]
    exact decoded (r := r) ((m.existence_iff (agreement t.guard q)).mp (m.collect q))
  given i := decoded (r := r) (m.valid i)

theorem Proved.decode (h : a.Valid) (m : Models t r) (d : Proved t x) : Decodes r x :=
  (m.closed h).contains d

theorem sound (h : a.Valid) (m : Models t r) {u w : Q} (d : Consequence t u w) : r u w :=
  (Proved.decode h m d).get h

end Hstar.Observation.Completion.Reflection.Board.Unary
