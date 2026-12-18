module

public import Hstar.Diffusion.Quadratic.OrderExtraction

/-!
# Extracting an entropy certificate from order and function lookups

The executable functions use names, boolean evidence and optional lookups.
The semantic interpretation enters only in the proofs.

-/

@[expose] public section
namespace Hstar.Diffusion.Quadratic

variable {A B X E I : Type}

open Filter Topology

/-- A chosen interval or the inputs erasing their siblings on a given side. -/
inductive Query (B E : Type) where
  | interval (d : Bounds E)
  | row (b : B)
  | column (b : B)
  deriving DecidableEq, Repr

namespace Query

variable (O : OrderIndex E) (op : B → E → E → Option E)

/-- An eraser can be anywhere in the order. -/
def hull : Query B E → Bounds E
  | .interval d => d
  | _ => O.full

def reversed (hi lo : Option E) : Bool :=
  match hi, lo with
  | some a, some b => O.le a b
  | _, _ => false

/-- Check an entire output interval. For an eraser query require the
largest output over all siblings to be below the smallest. -/
def covers (q : Query B E) (d : Bounds E) : Bool :=
  match q with
  | .interval t => O.le t.lo d.lo && O.le d.hi t.hi
  | .row b => reversed O (op b d.hi O.full.hi) (op b d.lo O.full.lo)
  | .column b => reversed O (op b O.full.hi d.hi) (op b O.full.lo d.lo)

def check (q : Query B E) (e : Option E) : Bool :=
  match e with
  | some a => covers O op q ⟨a,a⟩
  | none => false

variable (q : I → Query B E)

/-- Candidate filtering is independent of the grammar and the proposal order. -/
def accept (i : I) (b : B) (c : Rectangle I) : Bool :=
  match O.image (op b) (fun j => hull O (q j)) c with
  | none => false
  | some out => covers O op (q i) out

def compile (i : I) (b : B) (cs : List (Rectangle I)) : Gate I :=
  Rectangle.compile (O.separates (fun j => hull O (q j))) (cs.filter (accept O op q i b))

/-- Enumerate wildcard and single-predicate premises independently from
two caller-selected shortlists. The first list varies more slowly. -/
def proposals (ls rs : List I) : List (Rectangle I) :=
  (none :: ls.map some).flatMap fun l => (none :: rs.map some).map fun r => ⟨l,r⟩

def offered (s : List I) : Option I → Prop
  | none => True
  | some i => i ∈ s

theorem mem_proposals (ls rs : List I) (c : Rectangle I) :
    c ∈ proposals ls rs ↔ offered ls c.left ∧ offered rs c.right := by
  rcases c with ⟨_|i, _|j⟩ <;> simp [proposals, offered]

theorem proposals_length (ls rs : List I) :
    (proposals ls rs).length = (ls.length + 1) * (rs.length + 1) := by
  unfold proposals
  rw [List.length_flatMap]
  simp only [List.length_map, List.length_cons, List.map_const', List.sum_replicate, smul_eq_mul]

/-- Exact logical coverage of the search, relative to available witnesses.
The maximum combining overlapping proofs need not give exact probabilities. -/
theorem search_iff {Y : Type} (P : I → Set Y) (i : I) (b : B) (ls rs : List I) (x y : Y) :
    (compile O op q i b (proposals ls rs)).hits P x y ↔
      ∃ c : Rectangle I, (offered ls c.left ∧ offered rs c.right) ∧
        accept O op q i b c ∧ c.holds P x y := by
  simp only [compile, Rectangle.compile_hits, List.mem_filter, mem_proposals, and_assoc]

variable {O} [PartialOrder X] {M : Algebra A B X} (D : EGraph M E)

def event : Query B E → Set X
  | .interval d => d.event D.val
  | .row b => {x | ∀ y z, M.op b x y = M.op b x z}
  | .column b => {y | ∀ x z, M.op b x y = M.op b z y}

def IsMonotone (M : Algebra A B X) : Prop :=
  ∀ b x y u v, x ≤ u → y ≤ v → M.op b x y ≤ M.op b u v

variable (ho : O.Sound D.val) (hf : IsMonotone M)

include ho in
theorem hull_sound (t : Query B E) : event D t ⊆ (hull O t).event D.val := by
  intro x hx
  cases t with
  | interval => exact hx
  | row | column => exact ho.all x

include ho in
private theorem reversed_sound {a b : E} {i j : B} {c d : E}
    (h : reversed O (D.opE i a b) (D.opE j c d)) :
    M.op i (D.val a) (D.val b) ≤ M.op j (D.val c) (D.val d) := by
  unfold reversed at h
  split at h
  · next u v hu hv =>
    rw [← D.opE_sound _ _ _ u hu, ← D.opE_sound _ _ _ v hv]
    exact ho.le _ _ h
  · contradiction

include ho hf in
theorem covers_sound {t : Query B E} {d : Bounds E} (hc : covers O D.opE t d) :
    d.event D.val ⊆ event D t := by
  intro x hx
  cases t with
  | interval t =>
    obtain ⟨hl, hu⟩ := Bool.and_eq_true_iff.mp hc
    exact ⟨(ho.le _ _ hl).trans hx.1, hx.2.trans (ho.le _ _ hu)⟩
  | row b =>
    have hr : M.op b (D.val d.hi) (D.val O.full.hi) ≤
        M.op b (D.val d.lo) (D.val O.full.lo) := reversed_sound D ho hc
    intro y z
    have h (u v : X) : M.op b x u ≤ M.op b x v :=
      (hf b _ _ _ _ hx.2 (ho.all u).2).trans
        (hr.trans (hf b _ _ _ _ hx.1 (ho.all v).1))
    exact le_antisymm (h y z) (h z y)
  | column b =>
    have hr : M.op b (D.val O.full.hi) (D.val d.hi) ≤
        M.op b (D.val O.full.lo) (D.val d.lo) := reversed_sound D ho hc
    intro y z
    have h (u v : X) : M.op b u x ≤ M.op b v x :=
      (hf b _ _ _ _ (ho.all u).2 hx.2).trans
        (hr.trans (hf b _ _ _ _ (ho.all v).1 hx.1))
    exact le_antisymm (h y z) (h z y)

include ho hf in
theorem check_sound {e : Option E} {t : Query B E} {x : X}
    (he : ∀ a, e = some a → D.val a = x) (hc : check O D.opE t e) : x ∈ event D t := by
  cases e with
  | none => contradiction
  | some a =>
    rw [← he a rfl]
    exact covers_sound D ho hf (d := ⟨a,a⟩) hc ⟨le_rfl, le_rfl⟩

include ho in
theorem separation :
    Rectangle.Separates (fun j => event D (q j)) (O.separates (fun j => hull O (q j))) :=
  fun i j h x hx hy => OrderIndex.separates_sound ho (fun a => hull O (q a)) i j h x
    (hull_sound D ho _ hx) (hull_sound D ho _ hy)

include ho hf in
theorem accept_sound (i : I) (b : B) (c : Rectangle I) (hc : accept O D.opE q i b c)
    (x y : X) (hxy : c.holds (fun j => event D (q j)) x y) :
    M.op b x y ∈ event D (q i) := by
  have lift (k : Option I) (z : X) (h : Rectangle.test (fun j => event D (q j)) k z) :
      Rectangle.test (fun j => (hull O (q j)).event D.val) k z := by
    cases k with
    | none => trivial
    | some i => exact hull_sound D ho (q i) h
  unfold accept at hc
  split at hc
  · contradiction
  · next d hd =>
    exact covers_sound D ho hf hc (OrderIndex.image_sound ho (hf b) (D.opE_sound b)
      (fun j => hull O (q j)) c hd x y ⟨lift _ _ hxy.1, lift _ _ hxy.2⟩)

variable (cs : I → B → List (Rectangle I))

def table (ho : O.Sound D.val) (hf : IsMonotone M) (cs : I → B → List (Rectangle I)) :
    PredicateTable M I where
  event i := event D (q i)
  gen i a := check O D.opE (q i) (D.genE a)
  gen_sound i a := check_sound D ho hf (D.genE_sound a)
  rule i b := compile O D.opE q i b (cs i b)
  valid _ _ := Rectangle.compile_valid (separation q D ho) _
  sound i b x y h := by
    obtain ⟨c, hc, hh⟩ := (Rectangle.compile_hits _ _ _ _ _).mp h
    exact accept_sound q D ho hf i b c (List.mem_filter.mp hc).2 x y hh

/-- Starting from zero removes all dependence on numerical graph weights.
Only the compiled nullary flags and gates are needed during optimization. -/
theorem certify [Finite B] (G : Grammar A B) (l r : B → I)
    (hl : ∀ b, q (l b) = .row b) (hr : ∀ b, q (r b) = .column b)
    (k : ℕ) (hp : 0 < G.p) (hp' : G.p < 1)
    (hs : PredicateTable.rate G l r ((table q D ho hf cs).iter G 0 k) < 1) :
    BoundedEntropy G M ∧
    ∃ μ : X → ℝ, (∀ x, Tendsto (fun n => (evolve G M n).mass x) atTop (𝓝 (μ x))) ∧
      HasSum μ 1 ∧ FiniteEntropy μ := by
  let T := table q D ho hf cs
  have h : T.Erasers l r := by
    constructor
    · intro b x hx
      change x ∈ event D (q (l b)) at hx
      rw [hl] at hx
      exact hx
    · intro b y hy
      change y ∈ event D (q (r b)) at hy
      rw [hr] at hy
      exact hy
  exact h.certify (T.zero G) k hp hp' hs

end Query

section Examples

private def boolIndex : OrderIndex Bool where
  full := ⟨false, true⟩
  le x y := !x || y
  nle x y := x && !y

private def boolQuery (_ : Unit) : Query Unit Bool := .interval ⟨true,true⟩

/-- For Boolean join, either child being true forces true. -/
example (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    Gate.eval (fun _ => p)
      (Query.compile boolIndex (fun _ x y => some (x || y)) boolQuery () ()
        [⟨some (),none⟩, ⟨none,some ()⟩]) = 1 - (1-p)*(1-p) := by
  change max (max p (max p 0)) (max (p + 0) (1 - (1-p)*(1-p))) = _
  have h : p ≤ 1 - (1-p)*(1-p) := by nlinarith
  rw [max_eq_left h0, max_self, add_zero, max_eq_right h, max_eq_right h]

/-- Unknown function entries cannot certify a rectangle. -/
example : Query.accept boolIndex (fun _ _ _ => none) boolQuery () ()
    ⟨some (), none⟩ = false := rfl

/-- Distinct labels with no negative evidence must not be summed. -/
example : Rectangle.pack (fun _ _ : Bool => false)
    [⟨some false, none⟩, ⟨some true, none⟩] = [⟨some true, none⟩] := rfl

/-- Opposite point intervals have a witnessed separation. -/
example : Rectangle.pack (boolIndex.separates (fun i => ⟨i,i⟩))
    [⟨some false, none⟩, ⟨some true, none⟩] =
      [⟨some false, none⟩, ⟨some true, none⟩] := rfl

end Examples

end Hstar.Diffusion.Quadratic
