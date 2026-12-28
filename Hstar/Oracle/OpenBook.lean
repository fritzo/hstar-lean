module

public import Hstar.Oracle.OpenRules

/-! # Finite ground proofs with two parameters per rule -/

@[expose] public section
namespace Hstar.Observation.Completion.Cut.Ground

variable {U : Type} (m : Frame U)

def raw (x : U) := m.pair (m.lit .ident) x
def ctx (x : U) := m.pair (m.lit .join) x
def lookup (b : Bool) (x y : U) :=
  m.pair (m.lit .zero) (m.pair (m.lit (Frame.bit b)) (m.pair x y))
def fits (b : Bool) (x y : U) :=
  m.pair (m.lit .succ) (m.pair (m.lit (Frame.bit b)) (m.pair x y))
def seq (x y z : U) := m.pair (m.lit .add) (m.pair x (m.pair y z))

inductive Label where
  | first
  | shift
  | lit (a : Atom)
  | node
  | wrap
  | empty
  | extend (b : Bool)
  | head (b : Bool)
  | tail (b c : Bool)
  | var (b : Bool)
  | zero
  | succ
  | add
  | mul
  | collect
  | row
  | refl
  | trans
  | high
  | low
  | left
  | right
  | join
  | curry
  | uncurry
  | classical
  | lift (b : Bool)
  | adj (b : Bool)
  | inst (b : Bool)
  | counit (b : Bool)
  | probe
  | bound
  | apart
  | diagonal
  | eqRefl
  | replace
  | disjoint
  | injective
  | addZ
  | addS
  | mulZ
  | mulS
  | induct

structure Clause (U : Type) where
  inputs : List U
  output : U

/-- No variable matching, arithmetic, freshness check or oracle in the compiler. -/
def rule (x y : U) : Label → Clause U
  | .first =>
    ⟨[],
      raw m m.first⟩
  | .shift =>
    ⟨[raw m x],
      raw m (m.shift x)⟩
  | .lit a =>
    ⟨[],
      raw m (m.lit a)⟩
  | .node =>
    ⟨[raw m x,
      raw m y],
      raw m (m.node x y)⟩
  | .wrap =>
    ⟨[raw m x],
      raw m (m.wrap x)⟩
  | .empty =>
    ⟨[],
      ctx m m.empty⟩
  | .extend b =>
    ⟨[ctx m x],
      ctx m (m.extend b x)⟩
  | .head b =>
    ⟨[ctx m x],
      lookup m b (m.extend b x) m.first⟩
  | .tail b c =>
    ⟨[lookup m b x y],
      lookup m b (m.extend c x) (m.shift y)⟩
  | .var b =>
    ⟨[lookup m b x y],
      fits m b x y⟩
  | .zero =>
    ⟨[ctx m x],
      fits m true x m.zero⟩
  | .succ =>
    ⟨[ctx m x,
      raw m y,
      fits m true x y],
      fits m true x (m.suc y)⟩
  | .add =>
    ⟨[ctx m x,
      raw m (m.hd y),
      raw m (m.tl y),
      fits m true x (m.hd y),
      fits m true x (m.tl y)],
      fits m true x (m.add (m.hd y) (m.tl y))⟩
  | .mul =>
    ⟨[ctx m x,
      raw m (m.hd y),
      raw m (m.tl y),
      fits m true x (m.hd y),
      fits m true x (m.tl y)],
      fits m true x (m.mul (m.hd y) (m.tl y))⟩
  | .collect =>
    ⟨[ctx m x,
      raw m y],
      fits m false x (m.collect y)⟩
  | .row =>
    ⟨[ctx m x,
      raw m y,
      fits m true x y],
      fits m false x (m.row y)⟩
  | .refl =>
    ⟨[ctx m x,
      raw m y],
      seq m x y y⟩
  | .trans =>
    ⟨[ctx m x,
      raw m (m.hd y),
      raw m (m.hd (m.tl y)),
      raw m (m.tl (m.tl y)),
      seq m x (m.hd y) (m.hd (m.tl y)),
      seq m x (m.hd (m.tl y)) (m.tl (m.tl y))],
      seq m x (m.hd y) (m.tl (m.tl y))⟩
  | .high =>
    ⟨[ctx m x,
      raw m y],
      seq m x y m.unit⟩
  | .low =>
    ⟨[ctx m x,
      raw m y],
      seq m x m.bot y⟩
  | .left =>
    ⟨[ctx m x,
      raw m (m.hd y),
      raw m (m.tl y)],
      seq m x (m.both (m.hd y) (m.tl y)) (m.hd y)⟩
  | .right =>
    ⟨[ctx m x,
      raw m (m.hd y),
      raw m (m.tl y)],
      seq m x (m.both (m.hd y) (m.tl y)) (m.tl y)⟩
  | .join =>
    ⟨[ctx m x,
      raw m (m.hd y),
      raw m (m.hd (m.tl y)),
      raw m (m.tl (m.tl y)),
      seq m x (m.hd y) (m.hd (m.tl y)),
      seq m x (m.hd y) (m.tl (m.tl y))],
      seq m x (m.hd y) (m.both (m.hd (m.tl y)) (m.tl (m.tl y)))⟩
  | .curry =>
    ⟨[ctx m x,
      raw m (m.hd y),
      raw m (m.hd (m.tl y)),
      raw m (m.tl (m.tl y)),
      seq m x (m.both (m.hd y) (m.hd (m.tl y))) (m.tl (m.tl y))],
      seq m x (m.hd y) (m.imp (m.hd (m.tl y)) (m.tl (m.tl y)))⟩
  | .uncurry =>
    ⟨[ctx m x,
      raw m (m.hd y),
      raw m (m.hd (m.tl y)),
      raw m (m.tl (m.tl y)),
      seq m x (m.hd y) (m.imp (m.hd (m.tl y)) (m.tl (m.tl y)))],
      seq m x (m.both (m.hd y) (m.hd (m.tl y))) (m.tl (m.tl y))⟩
  | .classical =>
    ⟨[ctx m x,
      raw m y],
      seq m x (m.deny (m.deny y)) y⟩
  | .lift b =>
    ⟨[ctx m x,
      raw m (m.hd y),
      raw m (m.tl y),
      seq m x (m.hd y) (m.tl y)],
      seq m (m.extend b x) (m.shift (m.hd y)) (m.shift (m.tl y))⟩
  | .adj b =>
    ⟨[ctx m x,
      raw m (m.hd y),
      raw m (m.tl y),
      seq m (m.extend b x) (m.shift (m.hd y)) (m.tl y)],
      seq m x (m.hd y) (m.quant b (m.tl y))⟩
  | .inst b =>
    ⟨[ctx m x,
      raw m (m.hd y),
      raw m (m.tl y),
      fits m b x (m.hd y)],
      seq m x (m.quant b (m.tl y)) (m.inst (m.tl y) (m.hd y))⟩
  | .counit b =>
    ⟨[ctx m x,
      raw m y],
      seq m (m.extend b x) (m.shift (m.quant b y)) y⟩
  | .probe =>
    ⟨[ctx m x,
      raw m (m.hd y),
      raw m (m.hd (m.tl y)),
      raw m (m.tl (m.tl y))],
      seq m x (m.node (m.wrap (m.hd (m.tl y))) (m.hd y))
        (m.imp (m.inst (m.hd (m.tl y)) (m.tl (m.tl y))) (m.node (m.tl (m.tl y)) (m.hd y)))⟩
  | .bound =>
    ⟨[ctx m x,
      raw m (m.hd y),
      raw m (m.hd (m.tl y)),
      raw m (m.tl (m.tl y)),
      seq m (m.extend false x) (m.both (m.shift (m.tl (m.tl y))) (m.hd (m.tl y)))
        (m.node m.first (m.shift (m.hd y)))],
      seq m x (m.tl (m.tl y)) (m.node (m.wrap (m.hd (m.tl y))) (m.hd y))⟩
  | .apart =>
    ⟨[ctx m x,
      raw m y],
      seq m (m.extend true (m.extend true x)) (m.both (m.shift (m.deny y)) (m.insert y))
        (m.node (m.row (m.shift m.first)) m.first)⟩
  | .diagonal =>
    ⟨[ctx m x],
      seq m (m.extend true x) (m.node (m.row m.first) m.first) m.bot⟩
  | .eqRefl =>
    ⟨[ctx m x,
      raw m y],
      seq m x m.unit (m.eq y y)⟩
  | .replace =>
    ⟨[ctx m x,
      raw m (m.hd y),
      raw m (m.hd (m.tl y)),
      raw m (m.tl (m.tl y))],
      seq m x (m.both (m.eq (m.hd y) (m.hd (m.tl y))) (m.inst (m.tl (m.tl y)) (m.hd (m.tl y))))
        (m.inst (m.tl (m.tl y)) (m.hd y))⟩
  | .disjoint =>
    ⟨[ctx m x,
      raw m y,
      fits m true x y],
      seq m x (m.eq (m.suc y) m.zero) m.bot⟩
  | .injective =>
    ⟨[ctx m x,
      raw m (m.hd y),
      raw m (m.tl y),
      fits m true x (m.hd y),
      fits m true x (m.tl y)],
      seq m x (m.eq (m.suc (m.hd y)) (m.suc (m.tl y))) (m.eq (m.hd y) (m.tl y))⟩
  | .addZ =>
    ⟨[ctx m x,
      raw m y,
      fits m true x y],
      seq m x m.unit (m.eq (m.add y m.zero) y)⟩
  | .addS =>
    ⟨[ctx m x,
      raw m (m.hd y),
      raw m (m.tl y),
      fits m true x (m.hd y),
      fits m true x (m.tl y)],
      seq m x m.unit (m.eq (m.add (m.hd y) (m.suc (m.tl y))) (m.suc (m.add (m.hd y) (m.tl y))))⟩
  | .mulZ =>
    ⟨[ctx m x,
      raw m y,
      fits m true x y],
      seq m x m.unit (m.eq (m.mul y m.zero) m.zero)⟩
  | .mulS =>
    ⟨[ctx m x,
      raw m (m.hd y),
      raw m (m.tl y),
      fits m true x (m.hd y),
      fits m true x (m.tl y)],
      seq m x m.unit (m.eq (m.mul (m.hd y) (m.suc (m.tl y)))
        (m.add (m.mul (m.hd y) (m.tl y)) (m.hd y)))⟩
  | .induct =>
    ⟨[ctx m x,
      raw m y],
      seq m x m.unit (m.progress y)⟩

def Clause.valid (db : U → Prop) (c : Clause U) :=
  (∀ z ∈ c.inputs, db z) → db c.output

local macro "from_clause " t:term : tactic =>
  `(tactic| simpa only [rule, Clause.valid, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true, true_implies, and_imp] using! $t)

theorem rules_iff (db : U → Prop) :
    m.Rules db ↔ ∀ l x y, (rule m x y l).valid db := by
  constructor
  · intro h l x y
    cases l <;> simp only [rule, Clause.valid, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true, true_implies, and_imp]
    case first => exact h.first
    case shift => exact h.shift x
    case lit a => exact h.lit a
    case node => exact h.node x y
    case wrap => exact h.wrap x
    case empty => exact h.empty
    case extend b => exact h.extend b x
    case head b => exact h.head b x
    case tail b c => exact h.tail b c x y
    case var b => exact h.var b x y
    case zero => exact h.zero x
    case succ => exact h.succ x y
    case add => exact h.add x y
    case mul => exact h.mul x y
    case collect => exact h.collect x y
    case row => exact h.row x y
    case refl => exact h.refl x y
    case trans => exact h.trans x y
    case high => exact h.high x y
    case low => exact h.low x y
    case left => exact h.left x y
    case right => exact h.right x y
    case join => exact h.join x y
    case curry => exact h.curry x y
    case uncurry => exact h.uncurry x y
    case classical => exact h.classical x y
    case lift b => exact h.lift b x y
    case adj b => exact h.adj b x y
    case inst b => exact h.inst b x y
    case counit b => exact h.counit b x y
    case probe => exact h.probe x y
    case bound => exact h.bound x y
    case apart => exact h.apart x y
    case diagonal => exact h.diagonal x
    case eqRefl => exact h.eqRefl x y
    case replace => exact h.replace x y
    case disjoint => exact h.disjoint x y
    case injective => exact h.injective x y
    case addZ => exact h.addZ x y
    case addS => exact h.addS x y
    case mulZ => exact h.mulZ x y
    case mulS => exact h.mulS x y
    case induct => exact h.induct x y
  intro h
  constructor
  · from_clause h (.first) m.first m.first
  · intro x
    from_clause h (.shift) x m.first
  · intro a
    from_clause h (.lit a) m.first m.first
  · intro x y
    from_clause h (.node) x y
  · intro x
    from_clause h (.wrap) x m.first
  · from_clause h (.empty) m.first m.first
  · intro b x
    from_clause h (.extend b) x m.first
  · intro b x
    from_clause h (.head b) x m.first
  · intro b c x y
    from_clause h (.tail b c) x y
  · intro b x y
    from_clause h (.var b) x y
  · intro x
    from_clause h (.zero) x m.first
  · intro x y
    from_clause h (.succ) x y
  · intro x y
    from_clause h (.add) x y
  · intro x y
    from_clause h (.mul) x y
  · intro x y
    from_clause h (.collect) x y
  · intro x y
    from_clause h (.row) x y
  · intro x y
    from_clause h (.refl) x y
  · intro x y
    from_clause h (.trans) x y
  · intro x y
    from_clause h (.high) x y
  · intro x y
    from_clause h (.low) x y
  · intro x y
    from_clause h (.left) x y
  · intro x y
    from_clause h (.right) x y
  · intro x y
    from_clause h (.join) x y
  · intro x y
    from_clause h (.curry) x y
  · intro x y
    from_clause h (.uncurry) x y
  · intro x y
    from_clause h (.classical) x y
  · intro b x y
    from_clause h (.lift b) x y
  · intro b x y
    from_clause h (.adj b) x y
  · intro b x y
    from_clause h (.inst b) x y
  · intro b x y
    from_clause h (.counit b) x y
  · intro x y
    from_clause h (.probe) x y
  · intro x y
    from_clause h (.bound) x y
  · intro x y
    from_clause h (.apart) x y
  · intro x
    from_clause h (.diagonal) x m.first
  · intro x y
    from_clause h (.eqRefl) x y
  · intro x y
    from_clause h (.replace) x y
  · intro x y
    from_clause h (.disjoint) x y
  · intro x y
    from_clause h (.injective) x y
  · intro x y
    from_clause h (.addZ) x y
  · intro x y
    from_clause h (.addS) x y
  · intro x y
    from_clause h (.mulZ) x y
  · intro x y
    from_clause h (.mulS) x y
  · intro x y
    from_clause h (.induct) x y

end Hstar.Observation.Completion.Cut.Ground
