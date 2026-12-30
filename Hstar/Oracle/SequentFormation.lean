module

public import Hstar.Oracle.SequentTranslation
import Hstar.Oracle.SequentTransfer

/-! # Closure under arbitrary certified folds
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Sequent
open Shallow
variable {U : Type} [Frame U]
local notation "B" => basis U
local notation "hd" => (Basis.hd B)
local notation "tl" => (Basis.tl B)
local notation "I" => (Basis.i B)
local notation "K" => (Basis.k B)
local notation "comp" => (Basis.dot B)
local notation "pack" => repack U
local notation "Q" => Cell U

def Two (r : Q → Q → Prop) (d : Q) (f : U) :=
  r (extend d d) (d.pull ((B).bin f hd tl))

def foldOutput (h : Recursion B) (f a : U) :=
  (B).bin ((B).foldWith h.fold f a) tl hd

variable {r : Cell U → Cell U → Prop} {d p : Cell U} {f a x y : U}

theorem output_seed (h : Recursion B) (f a : U) :
    comp (foldOutput h f a) (start U) = f := by
  rw [foldOutput,(B).bin_dot,start,Basis.plug,(B).hd_push,(B).tl_push,h.seed,(B).right]

theorem output_next (h : Recursion B) (f a : U) :
    comp (foldOutput h f a) (advance U) = (B).bin a (foldOutput h f a) tl := by
  rw [foldOutput,(B).bin_dot,advance,(B).hd_push,(B).tl_push]
  exact h.next _ _ _ _

theorem output_pack (h : Recursion B) (f a : U) :
    comp (foldOutput h f a) pack = foldOutput h f a := by
  rw [foldOutput,(B).bin_dot,repack,(B).hd_push,(B).tl_push]

namespace Logic
variable (c : Logic r)
include c

theorem applyTwo (h : Two r d f) (u : r p (d.pull x)) (v : r p (d.pull y)) :
    r p (d.pull ((B).bin f x y)) := by
  have k := c.pull h ((B).push x y)
  simp only [extend,Cell.meet_pull,Cell.pull_pull,(B).bin_dot,(B).hd_push,(B).tl_push] at k
  exact c.trans (c.pair u v) k

theorem foldClosed (h : Recursion B) (b : Constructors r d) (i : Inducts r d)
    (seed : r d (d.pull f)) (act : Two r d a)
    (w : Covers r (agreement d (d.pull (foldOutput h f a)))) :
    Two r d ((B).foldWith h.fold f a) := by
  let q := d.pull (foldOutput h f a)
  have startQ : r d (q.pull (start U)) := by
    unfold q
    rw [Cell.pull_pull,output_seed h]
    exact seed
  have stepQ : r d (bound d (arrow q (q.pull (advance U)))) := by
    apply c.close
    rw [arrow_pull,Cell.pull_pull q (advance U),advance_pack]
    unfold q
    rw [Cell.pull_pull,Cell.pull_pull,output_pack,output_next h]
    apply c.introArrow
    exact c.applyTwo act (c.right _ _) (c.trans (c.left _ _) (c.right _ _))
  have iq := c.induction b.toGrowth i w
  have allQ := c.useArrow (c.useArrow (c.trans (c.truth d) iq) startQ) stepQ
  have rev := c.pull (c.inside allQ) ((B).push tl hd)
  simp only [extend,Cell.meet_pull,Cell.pull_pull,repack,foldOutput,(B).bin_dot,
    (B).hd_push,(B).tl_push] at rev
  exact c.exchange rev

theorem binary (h : Recursion B) (b : Constructors r d) (i : Inducts r d)
    (w : Collection r d)
    (v : Binary B h.fold f) : Two r d f := by
  induction v with
  | ignore =>
    have e : (B).bin (comp K (B).inr) hd tl = comp (B).inr hd := by
      rw [Basis.bin,(B).assoc,Frame.drop]
    have n := c.pull b.next hd
    rw [Cell.pull_pull,← e] at n
    exact c.trans (c.left _ _) n
  | iterate _ ih =>
    exact c.foldClosed h b i (f := I) (by rw [pull_id]; exact c.refl _) ih (w _)
  | start _ ih => exact c.foldClosed h b i (c.trans (c.truth _) b.seed) ih (w _)

theorem forms (h : Recursion B) (b : Constructors r d) (i : Inducts r d)
    (w : Collection r d) : Forms r d h := by
  intro Γ x v
  induction v with
  | here => exact c.left _ _
  | skip _ ih =>
    have u := c.pull ih tl
    rw [Cell.pull_pull] at u
    exact c.trans (c.right _ _) u
  | seed => exact c.trans (c.truth _) b.seed
  | @next _ x _ ih =>
    have u := c.pull b.next x
    rw [Cell.pull_pull] at u
    exact c.trans ih u
  | binary t _ _ ix iy => exact c.applyTwo (c.binary h b i w t) ix iy

end Logic

end Hstar.Observation.Completion.Reflection.Sequent
