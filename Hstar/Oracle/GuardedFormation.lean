module

public import Hstar.Oracle.GuardedDecoder
public import Hstar.Oracle.SequentFormation
public import Hstar.Oracle.SequentInduction
import Hstar.Oracle.SequentTransfer

/-! # Closure on generated inputs and the elimination of case analysis
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Sequent.Guarded
open Shallow
variable {U : Type} [Frame U]
local notation "B" => basis U
local notation "hd" => (Basis.hd B)
local notation "tl" => (Basis.tl B)
local notation "I" => (Basis.i B)
local notation "K" => (Basis.k B)
local notation "comp" => (Basis.dot B)
local notation "unit" => trivialQ U
local notation "pack" => repack U
local notation "Q" => Cell U

/-- The induction premise tests just one predicate, the environment itself.
The two fields of the environment are a datum and the parameter. -/
def Seeded (r : Q → Q → Prop) (d : Q) :=
  let q := test I
  r ((q.pull (start U)).meet (bound d (arrow q (q.pull (advance U))))) (bound d q)

structure Rules (r : Q → Q → Prop) (d : Q) (m : Machine U) : Prop
    extends Logic r, Growth r d where
  reads : Reads r d m
  seeded : Seeded r d
  collect : Collection r d

def output (m : Machine U) (f a : U) :=
  (B).bin ((B).foldWith m.fold f a) tl hd

theorem outputSeed (m : Machine U) (f a : U) :
    comp (output m f a) (start U) = f := by
  rw [output,(B).bin_dot,start,Basis.plug,(B).hd_push,(B).tl_push,m.foldSeed,(B).right]

theorem outputPack (m : Machine U) (f a : U) :
    comp (output m f a) pack = output m f a := by
  rw [output,(B).bin_dot,repack,(B).hd_push,(B).tl_push]

namespace Rules
variable {r : Cell U → Cell U → Prop} {d : Cell U} {m : Machine U} {f a : U}
variable (c : Rules r d m)
include c

theorem inducts : Inducts r d := by
  have e : r unit (inductionQuery d (test I)) :=
    c.introArrow (c.introArrow (c.trans (c.pair (c.trans (c.left _ _) (c.right _ _))
      (c.right _ _)) c.seeded))
  intro p
  have k := c.pull e p
  rw [unit_pull,induction_pull,test_lift,(B).left] at k
  rwa [induction_eq]

theorem allQueries (q : Q) : r unit (inductionQuery d q) :=
  c.toLogic.induction c.toGrowth c.inducts (c.collect q)

end Rules

/-- The formation argument uses only induction for queries.
It is independent of set membership and the set domain. -/
structure Iteration (r : Q → Q → Prop) (d : Q) (m : Machine U) : Prop
    extends Logic r, Growth r d where
  reads : Reads r d m
  allQueries : ∀ q, r unit (inductionQuery d q)

namespace Iteration
variable {r : Cell U → Cell U → Prop} {d : Cell U} {m : Machine U} {f a : U}
variable (c : Iteration r d m)
include c

theorem cases : Cases r d := by
  intro p q seed more
  have step : r p (bound d (arrow q (q.pull (advance U)))) := by
    apply c.toLogic.close
    rw [arrow_pull,Cell.pull_pull,advance_pack]
    exact c.introArrow (c.trans (c.left _ _) more)
  exact c.useArrow (c.useArrow (c.trans (c.truth p) (c.allQueries q)) seed) step

theorem foldClosed (seed : r d (d.pull f)) (act : Two r d a) :
    Two r d ((B).foldWith m.fold f a) := by
  let q := d.pull (output m f a)
  have startQ : r d (q.pull (start U)) := by
    unfold q
    rw [Cell.pull_pull,outputSeed m]
    exact seed
  have stepQ : r d (bound d (arrow q (q.pull (advance U)))) := by
    apply c.close
    rw [arrow_pull,Cell.pull_pull q (advance U),advance_pack]
    unfold q
    rw [Cell.pull_pull,Cell.pull_pull,outputPack,output, (B).bin_dot,
      advance,(B).hd_push,(B).tl_push]
    apply c.introArrow
    apply Machine.transport c.toLogic (Machine.foldNext c.toLogic c.reads f a tl
      (c.trans (c.left _ _) (c.left _ _)))
    exact c.toLogic.applyTwo act (c.right _ _) (c.trans (c.left _ _) (c.right _ _))
  have iq := c.allQueries q
  have allQ := c.useArrow (c.useArrow (c.trans (c.truth d) iq) startQ) stepQ
  have rev := c.pull (c.inside allQ) ((B).push tl hd)
  simp only [extend,Cell.meet_pull,Cell.pull_pull,repack,q,output,(B).bin_dot,
    (B).hd_push,(B).tl_push] at rev
  exact c.exchange rev

theorem binary (v : Binary B m.fold f) : Two r d f := by
  induction v with
  | ignore =>
    have e : (B).bin (comp K (B).inr) hd tl = comp (B).inr hd := by
      rw [Basis.bin,(B).assoc,Frame.drop]
    have n := c.pull c.next hd
    rw [Cell.pull_pull,← e] at n
    exact c.trans (c.left _ _) n
  | iterate _ ih =>
    exact c.foldClosed (f := I) (by rw [pull_id]; exact c.refl _) ih
  | start _ ih => exact c.foldClosed (c.trans (c.truth _) c.seed) ih

theorem forms {Γ x} (v : Datum B m.fold Γ x) : r (context d Γ) (d.pull x) := by
  induction v with
  | here => exact c.left _ _
  | skip _ ih =>
    have u := c.pull ih tl
    rw [Cell.pull_pull] at u
    exact c.trans (c.right _ _) u
  | seed => exact c.trans (c.truth _) c.seed
  | @next _ x _ ih =>
    have u := c.pull c.next x
    rw [Cell.pull_pull] at u
    exact c.trans ih u
  | binary t _ _ ix iy => exact c.toLogic.applyTwo (c.binary t) ix iy

end Iteration

namespace Rules
variable {r : Cell U → Cell U → Prop} {d : Cell U} {m : Machine U} {f a : U}
variable (c : Rules r d m)
include c

theorem iteration : Iteration r d m :=
  ⟨c.toLogic, c.toGrowth, c.reads, c.allQueries⟩

theorem cases : Cases r d := c.iteration.cases

theorem foldClosed (seed : r d (d.pull f)) (act : Two r d a) :
    Two r d ((B).foldWith m.fold f a) := c.iteration.foldClosed seed act

theorem binary (v : Binary B m.fold f) : Two r d f := c.iteration.binary v

theorem forms {Γ x} (v : Datum B m.fold Γ x) : r (context d Γ) (d.pull x) :=
  c.iteration.forms v

end Rules


end Hstar.Observation.Completion.Reflection.Sequent.Guarded
