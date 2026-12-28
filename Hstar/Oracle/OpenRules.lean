module

public import Hstar.Oracle.OpenKernel

/-! # Unary Horn presentation of the open kernel -/

@[expose] public section
namespace Hstar.Observation.Completion.Cut.Frame
variable {U : Type} (m : Frame U)

def bit (b : Bool) := if b then Atom.ident else Atom.join
def empty := m.pair (m.lit .zero) (m.lit .zero)
def extend (b : Bool) (g : U) := m.pair (m.lit (bit b)) g
def context : Context → U
  | [] => m.empty
  | b :: g => m.extend b (context g)

def zero := m.lit .zero
def bot := m.lit .ident
def suc (a : U) := m.node (m.lit .succ) a
def add (a b : U) := m.node (m.node (m.lit .add) a) b
def mul (a b : U) := m.node (m.node (m.lit .mul) a) b
def row (a : U) := m.node (m.lit .row) a
def neg (p : U) := m.wrap (m.shift p)
def both (p q : U) := m.node (m.node (m.lit .join) p) q
def imp (p q : U) := m.neg (m.both p (m.neg q))
def deny (p : U) := m.imp p m.bot
def unit := m.imp m.bot m.bot
def ann (p : U) := m.wrap (m.node m.first (m.shift p))
def eq (a b : U) := m.both (m.node (m.ann b) a) (m.node (m.ann a) b)
def num (p : U) := m.both (m.eq (m.node (m.lit .cast) p) p) (m.eq (m.node (m.lit .test) p) m.bot)
def all (p : U) := m.wrap (m.neg p)
def allNat (p : U) := m.all (m.imp (m.num m.first) p)
def quant (b : Bool) (p : U) := if b then m.allNat p else m.all p
def collect (p : U) :=
  m.wrap (m.allNat (m.imp (m.insert p) (m.node (m.shift m.first) m.first)))
def progress (a : U) :=
  m.imp (m.node a m.zero) (m.imp
    (m.allNat (m.imp (m.node (m.shift a) m.first) (m.node (m.shift a) (m.suc m.first))))
    (m.allNat (m.node (m.shift a) m.first)))

/- All judgments are applications of the same unary predicate. -/
variable (db : U → Prop)
def raw (p : U) := db (m.pair (m.lit .ident) p)
def ctx (g : U) := db (m.pair (m.lit .join) g)
def lookup (b : Bool) (g p : U) :=
  db (m.pair (m.lit .zero) (m.pair (m.lit (bit b)) (m.pair g p)))
def fits (b : Bool) (g p : U) :=
  db (m.pair (m.lit .succ) (m.pair (m.lit (bit b)) (m.pair g p)))
def seq (g p q : U) := db (m.pair (m.lit .add) (m.pair g (m.pair p q)))

/-- These are literal two-variable clauses. Only projections appear in the body. -/
def three (f : U → U → U → Prop) := ∀ g w, f g (m.hd w) (m.tl w)
def four (f : U → U → U → U → Prop) :=
  ∀ g w, f g (m.hd w) (m.hd (m.tl w)) (m.tl (m.tl w))

theorem three_iff (f : U → U → U → Prop) : m.three f ↔ ∀ g p q, f g p q := by
  refine ⟨fun h g p q => ?_, fun h g w => h g _ _⟩
  simpa only [m.hd_pair, m.tl_pair] using h g (m.pair p q)

theorem four_iff (f : U → U → U → U → Prop) : m.four f ↔ ∀ g p q r, f g p q r := by
  refine ⟨fun h g p q r => ?_, fun h g w => h g _ _ _⟩
  simpa only [m.hd_pair, m.tl_pair] using h g (m.pair p (m.pair q r))

/-- Bool and Atom index finite lists of clauses. Only U variables are instantiated. -/
structure Rules : Prop where
  first : m.raw db m.first
  shift : ∀ p, m.raw db p → m.raw db (m.shift p)
  lit : ∀ a, m.raw db (m.lit a)
  node : ∀ p q, m.raw db p → m.raw db q → m.raw db (m.node p q)
  wrap : ∀ p, m.raw db p → m.raw db (m.wrap p)
  empty : m.ctx db m.empty
  extend : ∀ b g, m.ctx db g → m.ctx db (m.extend b g)
  head : ∀ b g, m.ctx db g → m.lookup db b (m.extend b g) m.first
  tail : ∀ b c g p, m.lookup db b g p → m.lookup db b (m.extend c g) (m.shift p)
  var : ∀ b g p, m.lookup db b g p → m.fits db b g p
  zero : ∀ g,
    m.ctx db g →
      m.fits db true g m.zero
  succ : ∀ g a,
    m.ctx db g → m.raw db a →
      m.fits db true g a →
      m.fits db true g (m.suc a)
  add : m.three fun g a b =>
    m.ctx db g → m.raw db a → m.raw db b →
      m.fits db true g a →
      m.fits db true g b →
      m.fits db true g (m.add a b)
  mul : m.three fun g a b =>
    m.ctx db g → m.raw db a → m.raw db b →
      m.fits db true g a →
      m.fits db true g b →
      m.fits db true g (m.mul a b)
  collect : ∀ g p,
    m.ctx db g → m.raw db p →
      m.fits db false g (m.collect p)
  row : ∀ g a,
    m.ctx db g → m.raw db a →
      m.fits db true g a →
      m.fits db false g (m.row a)
  refl : ∀ g p,
    m.ctx db g → m.raw db p →
      m.seq db g p p
  trans : m.four fun g p q r =>
    m.ctx db g → m.raw db p → m.raw db q → m.raw db r →
      m.seq db g p q →
      m.seq db g q r →
      m.seq db g p r
  high : ∀ g p,
    m.ctx db g → m.raw db p →
      m.seq db g p m.unit
  low : ∀ g p,
    m.ctx db g → m.raw db p →
      m.seq db g m.bot p
  left : m.three fun g p q =>
    m.ctx db g → m.raw db p → m.raw db q →
      m.seq db g (m.both p q) p
  right : m.three fun g p q =>
    m.ctx db g → m.raw db p → m.raw db q →
      m.seq db g (m.both p q) q
  join : m.four fun g p q r =>
    m.ctx db g → m.raw db p → m.raw db q → m.raw db r →
      m.seq db g p q →
      m.seq db g p r →
      m.seq db g p (m.both q r)
  curry : m.four fun g p q r =>
    m.ctx db g → m.raw db p → m.raw db q → m.raw db r →
      m.seq db g (m.both p q) r →
      m.seq db g p (m.imp q r)
  uncurry : m.four fun g p q r =>
    m.ctx db g → m.raw db p → m.raw db q → m.raw db r →
      m.seq db g p (m.imp q r) →
      m.seq db g (m.both p q) r
  classical : ∀ g p,
    m.ctx db g → m.raw db p →
      m.seq db g (m.deny (m.deny p)) p
  lift : ∀ b, m.three fun g p q =>
    m.ctx db g → m.raw db p → m.raw db q →
      m.seq db g p q →
      m.seq db (m.extend b g) (m.shift p) (m.shift q)
  adj : ∀ b, m.three fun g p q =>
    m.ctx db g → m.raw db p → m.raw db q →
      m.seq db (m.extend b g) (m.shift p) q →
      m.seq db g p (m.quant b q)
  inst : ∀ b, m.three fun g a p =>
    m.ctx db g → m.raw db a → m.raw db p →
      m.fits db b g a →
      m.seq db g (m.quant b p) (m.inst p a)
  counit : ∀ b, ∀ g p,
    m.ctx db g → m.raw db p →
      m.seq db (m.extend b g) (m.shift (m.quant b p)) p
  probe : m.four fun g a p r =>
    m.ctx db g → m.raw db a → m.raw db p → m.raw db r →
      m.seq db g (m.node (m.wrap p) a) (m.imp (m.inst p r) (m.node r a))
  bound : m.four fun g a p q =>
    m.ctx db g → m.raw db a → m.raw db p → m.raw db q →
      m.seq db (m.extend false g) (m.both (m.shift q) p) (m.node m.first (m.shift a)) →
      m.seq db g q (m.node (m.wrap p) a)
  apart : ∀ g p,
    m.ctx db g → m.raw db p →
      m.seq db (m.extend true (m.extend true g)) (m.both (m.shift (m.deny p)) (m.insert p))
        (m.node (m.row (m.shift m.first)) m.first)
  diagonal : ∀ g,
    m.ctx db g →
      m.seq db (m.extend true g) (m.node (m.row m.first) m.first) m.bot
  eqRefl : ∀ g a,
    m.ctx db g → m.raw db a →
      m.seq db g m.unit (m.eq a a)
  replace : m.four fun g a b p =>
    m.ctx db g → m.raw db a → m.raw db b → m.raw db p →
      m.seq db g (m.both (m.eq a b) (m.inst p b)) (m.inst p a)
  disjoint : ∀ g a,
    m.ctx db g → m.raw db a →
      m.fits db true g a →
      m.seq db g (m.eq (m.suc a) m.zero) m.bot
  injective : m.three fun g p q =>
    m.ctx db g → m.raw db p → m.raw db q →
      m.fits db true g p →
      m.fits db true g q →
      m.seq db g (m.eq (m.suc p) (m.suc q)) (m.eq p q)
  addZ : ∀ g a,
    m.ctx db g → m.raw db a →
      m.fits db true g a →
      m.seq db g m.unit (m.eq (m.add a m.zero) a)
  addS : m.three fun g p q =>
    m.ctx db g → m.raw db p → m.raw db q →
      m.fits db true g p →
      m.fits db true g q →
      m.seq db g m.unit (m.eq (m.add p (m.suc q)) (m.suc (m.add p q)))
  mulZ : ∀ g a,
    m.ctx db g → m.raw db a →
      m.fits db true g a →
      m.seq db g m.unit (m.eq (m.mul a m.zero) m.zero)
  mulS : m.three fun g p q =>
    m.ctx db g → m.raw db p → m.raw db q →
      m.fits db true g p →
      m.fits db true g q →
      m.seq db g m.unit (m.eq (m.mul p (m.suc q)) (m.add (m.mul p q) p))
  induct : ∀ g a,
    m.ctx db g → m.raw db a →
      m.seq db g m.unit (m.progress a)

end Hstar.Observation.Completion.Cut.Frame
