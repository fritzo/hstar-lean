module

import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.FreshOrbit
public import Hstar.Oracle.FreshTranslation
import Hstar.Oracle.FreshTransfer

/-! # Formation as a consequence of ranked induction

The predicate saying that a fold returns data is itself a ranked
query. Both arithmetic operations therefore use the same closure
argument. No rule for the range of a recursively defined function is
required.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Small
open Shallow Generation
open Shallow.Basis (concrete bin_at push_at hd_pair tl_pair)
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)

def Two (r : Query → Query → Prop) (d : Query) (f : Completion) :=
  r (extend d d) (d.pull (concrete.bin f hd tl))

def foldOutput (k f a : Completion) :=
  concrete.bin (concrete.foldWith (Splits.fold k) f a) tl hd

variable {r : Query → Query → Prop} {d p : Query} {z s k f a x y : Completion}

theorem bin_comp (f x y u : Completion) : comp (concrete.bin f x y) u =
    concrete.bin f (comp x u) (comp y u) := concrete.bin_dot _ _ _ _

theorem output_seed (h : Splits z s k) (f a : Completion) :
    comp (foldOutput k f a) (start z) = f := by
  apply ext_app
  intro t
  simp only [comp_apply,foldOutput,start,Shallow.Basis.plug,show concrete.i = I from rfl,
    bin_at,push_at,hd_pair,tl_pair,k_apply,identity_apply,h.isFold.seed]

theorem output_next (h : Splits z s k) (f a : Completion) :
    comp (foldOutput k f a) (advance s) = concrete.bin a (foldOutput k f a) tl := by
  apply ext_app
  intro t
  simp only [comp_apply,foldOutput,advance,bin_at,push_at,hd_pair,tl_pair,h.isFold.next]

theorem output_pack (k f a : Completion) : comp (foldOutput k f a) pack = foldOutput k f a := by
  rw [foldOutput,bin_comp,pack,hd_push,tl_push]

namespace Logic
variable (c : Logic r)
include c

theorem applyTwo (h : Two r d f) (u : r p (d.pull x)) (v : r p (d.pull y)) :
    r p (d.pull (concrete.bin f x y)) := by
  have k := c.pull h (concrete.push x y)
  simp only [extend,Query.meet_pull,Query.pull_pull,bin_comp,hd_push,tl_push] at k
  exact c.trans (c.pair u v) k

theorem foldClosed (h : Splits z s k) (b : Constructors r d z s) (i : Inducts r d z s k)
    (seed : r d (d.pull f)) (act : Two r d a)
    (w : Covers r (agreement d (d.pull (foldOutput k f a)))) :
    Two r d (concrete.foldWith (Splits.fold k) f a) := by
  let q := d.pull (foldOutput k f a)
  have startQ : r d (q.pull (start z)) := by
    unfold q
    rw [Query.pull_pull,output_seed h]
    exact seed
  have stepQ : r d (bound d (arrow q (q.pull (advance s)))) := by
    apply c.close
    rw [arrow_pull,Query.pull_pull q (advance s),advance_pack]
    unfold q
    rw [Query.pull_pull,Query.pull_pull,output_pack,output_next h]
    apply c.introArrow
    exact c.applyTwo act (c.right _ _) (c.trans (c.left _ _) (c.right _ _))
  have iq := c.induction b i w
  have allQ := c.useArrow (c.useArrow (c.trans (c.truth d) iq) startQ) stepQ
  have rev := c.pull (c.inside allQ) (concrete.push tl hd)
  simp only [extend,Query.meet_pull,Query.pull_pull,pack,foldOutput,bin_comp,
    hd_push,tl_push] at rev
  exact c.exchange rev

theorem binary (h : Splits z s k) (b : Constructors r d z s) (i : Inducts r d z s k)
    (w : Collection r d)
    (v : Binary (Enumerated.language z s (Splits.fold k)) (Splits.fold k) f) : Two r d f := by
  induction v with
  | ignore =>
    have e : concrete.bin (comp K s) hd tl = comp s hd := by
      apply ext_app
      intro t
      rw [bin_at,comp_apply,comp_apply,k_apply]
    have n := c.pull b.next hd
    rw [Query.pull_pull,← e] at n
    exact c.trans (c.left _ _) n
  | iterate _ ih =>
    exact c.foldClosed h b i (f := I) (by rw [pull_id]; exact c.refl _) ih (w _)
  | start _ ih => exact c.foldClosed h b i (c.trans (c.truth _) b.seed) ih (w _)

theorem forms (h : Splits z s k) (b : Constructors r d z s) (i : Inducts r d z s k)
    (w : Collection r d) : Forms r d z s k := by
  intro Γ x v
  induction v with
  | here => exact c.left _ _
  | skip _ ih =>
    have u := c.pull ih tl
    rw [Query.pull_pull] at u
    exact c.trans (c.right _ _) u
  | seed => exact c.trans (c.truth _) b.seed
  | @next _ x _ ih =>
    have u := c.pull b.next x
    rw [Query.pull_pull] at u
    exact c.trans ih u
  | binary t _ _ ix iy => exact c.applyTwo (c.binary h b i w t) ix iy

end Logic
end Hstar.Observation.Completion.Reflection.Small
