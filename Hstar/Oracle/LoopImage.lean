module

public import Hstar.Oracle.LoopProof
public import Hstar.Oracle.RankFoldSound
import Hstar.Oracle.RankFoldMap
import Hstar.Oracle.UnaryHomEntries

/-! # Reading entries through the quotient by denotation

Only rank validation needs a change of quotient. Each resulting rank
can be paired with the original body. Hence the hypotheses on the
membership program and callbacks can stay in the original alphabet.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Loop.Image
open RankFold Sequent LocalData Board
open Board.Unary (Hom Decodes)
open Reflection.Finite (Alphabet Program)
variable {b : Base} {a : Alphabet} {w : Term}
local notation "U" => Program (tags a)
local notation "Q" => Cell (Program (tags a))
local notation "E" => Entry (tags a)
local notation "B" => Sequent.basis (Program (tags a))

section
variable (h : a.OrbitValid)

/-- The label and body agree after identification. -/
def Reads (p : E) (x : Q) := (identify h).entry p = (identify h).entry (send x)

/-- Every key denotes a pair of queries with a valid entailment. -/
def Valid (x : U) :=
  Decodes (Finite.Implies (tags_valid (semantic_valid h))) ((identify h).run x)

end

variable {h : a.OrbitValid} {p q t : Entry (tags a)}
variable {x y : Cell (Program (tags a))}
local notation "F" => identify h
local notation "V" => tags_valid (semantic_valid h)

theorem read (d : ((F).entry p).Good) : ∃ x : Q, Reads h p x := by
  obtain ⟨n,e⟩ := d.read
  refine ⟨⟨n,p.body⟩,?_⟩
  change (F).run p.index = stage _ n at e
  simp only [Reads,Hom.entry,send,(F).stage,e]

theorem Reads.pull (d : Reads h p x) (u : U) : Reads h (p.pull u) (x.pull u) := by
  rw [Reads,(F).pull,← send_pull,(F).pull,d]

theorem Reads.neg (d : Reads h p x) : Reads h p.neg x.neg := by
  rw [Reads,(F).neg,← send_neg,(F).neg,d]

theorem Reads.all (d : Reads h p x) : Reads h p.all x.all := by
  rw [Reads,(F).all,← send_all,(F).all,d]

theorem Reads.denial (d : Reads h p x) : Reads h (Board.denial p) (reject x) := by
  rw [Reads,(F).denial,← denial_eq,(F).denial,d]

theorem pair (l : Reads h p x) (r : Reads h q y) :
    Valid h (tuple p.key q.key) ↔ Finite.Implies (tags_valid h) x y := by
  rw [Valid,(F).pair,(F).key,(F).key,l,r,(F).send,(F).send]
  have e : Finite.Implies V ((F).cell x) ((F).cell y) ↔
      Finite.Implies (tags_valid h) x y := by
    simp only [Finite.Implies,Finite.Sat,Hom.cell,run_identify]
  rw [← e]
  exact ⟨fun d => d.get V,Unary.decoded⟩

variable (h) (v : ∀ {m}, b.accept a m → Count ((identify h).run m))
include v

theorem product (e : RankFold.Product (b.accept a) p q t) :
    Unary.Product tuple ((F).entry p) ((F).entry q) ((F).entry t) :=
  (RankFold.product_iff (semantic_computes h) V ..).mp (mapProduct (F) v e)

theorem meet (e : RankFold.Product (b.accept a) p q t) (l : Reads h p x) (r : Reads h q y) :
    Reads h t (x.meet y) := by
  have k := product h v e
  rw [l,r,(F).send,(F).send] at k
  rw [Reads,(F).send,mapMeet]
  exact Unary.productRead V k

theorem arrowRead (e : Imp (b.accept a) p q t) (l : Reads h p x) (r : Reads h q y) :
    Reads h t (arrow x y) := by
  obtain ⟨_,d,rfl⟩ := e
  exact (meet h v d l r.neg).neg

omit v in
private theorem rebase_set {A : Type} [e : Frame A] (z s f : A) (g u x : Cell A) :
    @bound A (rebase e z s f) g (@iffQuery A (rebase e z s f) u x) = bound g (iffQuery u x) := by
  unfold bound iffQuery arrow
  rfl

omit v in
theorem set_eq (b : Base) (w : Term) (x : Q) :
    (matchSet b a w x : Q) = @bound U (Finite.frame (tags a)) (show Q from b.guard a)
      (iffQuery (⟨0,Finite.code (tags a) w⟩ : Q) (x.pull ((B).lift (B).tl))) :=
  @rebase_set U (Finite.frame (tags a)) (term a a.z) (term a a.s) (term a a.fold)
    (show Q from b.guard a)
    ⟨0,Finite.code (tags a) w⟩ (x.pull ((B).lift (B).tl))

theorem check (e : Check b a w (b.accept a) q t) :
    ∃ x : Q, Reads h t (matchSet b a w x) := by
  obtain ⟨_,m,_,n,_,k,_,d,rfl⟩ := e
  have e : ((F).entry q).Good := by
    obtain ⟨_,j,_⟩ := n
    exact (Unary.inputs V (product h v j)).1
  obtain ⟨x,f⟩ := read e
  let u : Q := ⟨0,term a w⟩
  let g : Q := b.guard a
  have i : Reads h (send u) u := rfl
  have j : Reads h (send g) g := rfl
  have y := f.pull ((B).lift (B).tl)
  have z := meet h v k (arrowRead h v m i y) (arrowRead h v n y i)
  refine ⟨x,?_⟩
  erw [set_eq]
  exact (arrowRead h v d (j.pull (B).hd) z).all

end Hstar.Observation.Completion.Reflection.Loop.Image
