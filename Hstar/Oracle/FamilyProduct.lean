module

public import Hstar.Oracle.FamilyContext

/-! # Dependent function space respects partial equivalences

Functions take related arguments to related results. Moving the output
relation along equality of inputs is essential for symmetry. Extensionality
holds as a rule about proofs, without identifying the underlying programs.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}
namespace Family
local notation "I" => Term.identity
local notation "U" => Finite.unc

/-- On a challenge pair, test the argument relation and then the output
relation over the context extended by the left argument. -/
def pi (a c : Ty) :=
  let e := second ◆ second
  let x := first ◆ first
  let y := second ◆ first
  let f := first ◆ first ◆ second
  let g := second ◆ first ◆ second
  let input := push (push x y) e
  let out := push (push (pointwise f x) (pointwise g y)) (push x e)
  Ty.any.every ((a.pull input).implies (c.pull out))

variable {g a c : Ty} {t u v w : Term}
section
variable (m : Interprets o s) (d : core b ⊆ s)
include m d

theorem pi_at (a c : Ty) (e f h : A) :
    At o (pi a c) e f h ↔
    ∀ x y, At o a e x y → At o c (couple o x e) (o.ap f x) (o.ap h y) := by
  simp only [At,pi,Ty.Fiber,Ty.all_iff m d,Ty.implies_iff m d,Ty.Has,m.push_at,m.dot,m.sub,
    m.couple_first d,m.couple_second d]
  constructor
  · intro k x y
    have l := k (couple o x y)
    rwa [m.couple_first d,m.couple_second d] at l
  exact fun h _ => h _ _

theorem Good.pi (i : Good o g a) (k : Good o (Family.extend g a) c) : Good o g (Family.pi a c) := by
  refine ⟨i.ctx,?_,?_⟩
  · intro e r
    constructor
    · intro f h p
      apply (pi_at m d ..).mpr
      intro x y j
      have l := (i.fiber r).symm j
      have b := (extended m d g a ..).mpr ⟨r,l⟩
      exact k.move b ((k.fiber (k.ctx.left b)).symm ((pi_at m d ..).mp p y x l))
    intro f h z p q
    apply (pi_at m d ..).mpr
    intro x y j
    have l := (i.fiber r).left j
    exact (k.fiber ((extended m d ..).mpr ⟨r,l⟩)).trans
      ((pi_at m d ..).mp p x x l) ((pi_at m d ..).mp q x y j)
  intro e e' f h r p
  apply (pi_at m d ..).mpr
  intro x y j
  have l := i.move (i.ctx.symm r) j
  exact k.move ((extended m d ..).mpr ⟨r,(i.fiber (i.ctx.left r)).left l⟩)
    ((pi_at m d ..).mp p x y l)

end

def call (t : Term) := pointwise (t ◆ second) first

variable (d : core b ⊆ s) (j : wiring ⊆ s)
include d

theorem Well.pi (i : Well s g a) (k : Well s (Family.extend g a) c) : Well s g (Family.pi a c) :=
  fun m => Good.pi m d (i m) (k m)

include j

theorem Related.lam (h : Related s (Family.extend g a) c t u) :
    Related s g (pi a c) (U ▹ t) (U ▹ u) := by
  apply (related_iff d j).mpr
  intro A _ o m e e' r
  have h := (related_iff d j).mp h m
  apply (pi_at m d ..).mpr
  intro x y i
  rw [m.beta d,m.beta d]
  exact h _ _ ((extended m d ..).mpr ⟨r,i⟩)

theorem Related.apply (f : Related s g (pi a c) t u) (x : Related s g a v w) :
    Related s g (inst c v) (pointwise t v) (pointwise u w) := by
  apply (related_iff d j).mpr
  intro A _ o m e e' r
  rw [inst_at m d,m.sub,m.sub]
  exact (pi_at m d ..).mp ((related_iff d j).mp f m _ _ r) _ _ ((related_iff d j).mp x m _ _ r)

theorem Related.funext_iff (p : Well s (Family.extend g a) c) :
    Related s g (pi a c) t u ↔ Related s (Family.extend g a) c (call t) (call u) := by
  rw [related_iff d j,related_iff d j]
  constructor
  · intro h A _ o m w z r
    obtain ⟨i,k⟩ := (extend_iff m d ..).mp r
    rw [call,call,m.sub,m.sub,m.dot,m.dot]
    have l : Rel o (Family.extend g a) (couple o (o.post first w) (o.post second w)) w := by
      rw [extend_iff m d,m.couple_first d,m.couple_second d]
      exact (extend_iff m d ..).mp ((p m).ctx.left r)
    exact (p m).move l ((pi_at m d ..).mp (h m _ _ i) _ _ k)
  intro h A _ o m e e' r
  apply (pi_at m d ..).mpr
  intro x y k
  have l := h m _ _ ((extended m d ..).mpr ⟨r,k⟩)
  rwa [call,call,m.sub,m.sub,m.dot,m.dot,m.couple_first d,m.couple_first d,
    m.couple_second d,m.couple_second d] at l

theorem Typed.eta (h : Typed s g (pi a c) t) :
    Related s g (pi a c) t (U ▹ call t) := by
  apply (related_iff d j).mpr
  intro A _ o m e e' i
  apply (pi_at m d ..).mpr
  intro x y k
  rw [m.beta d,call,m.sub,m.dot,m.couple_first d,m.couple_second d]
  exact (pi_at m d ..).mp ((related_iff d j).mp h m _ _ i) x y k

theorem Typed.beta (h : Typed s (Family.extend g a) c t) (x : Typed s g a u) :
    Related s g (inst c u) (pointwise (U ▹ t) u) (t ◆ graph u) := by
  apply (related_iff d j).mpr
  intro A _ o m e e' i
  rw [inst_at m d,m.sub,m.beta d,m.dot,graph,m.push_at,m.identity]
  exact (related_iff d j).mp h m _ _
    ((extended m d ..).mpr ⟨i,(related_iff d j).mp x m _ _ i⟩)

/-- The converse of abstraction needs the original bodies to respect
noncanonical representations of the extended environment. -/
theorem Typed.abstract_iff (k : Well s (Family.extend g a) c)
    (i : Typed s (Family.extend g a) c t) (l : Typed s (Family.extend g a) c u) :
    Related s g (pi a c) (U ▹ t) (U ▹ u) ↔ Related s (Family.extend g a) c t u := by
  refine ⟨fun h => ?_,Related.lam d j⟩
  apply (pointwise_iff d j k l).mpr
  intro A _ o m w r
  obtain ⟨p,q⟩ := (extend_iff m d ..).mp r
  have v : Rel o (Family.extend g a) w (couple o (o.post first w) (o.post second w)) := by
    rw [extend_iff m d,m.couple_first d,m.couple_second d]
    exact ⟨p,q⟩
  have z := (pi_at m d ..).mp ((related_iff d j).mp h m _ _ p) _ _ q
  rw [m.beta d,m.beta d] at z
  have a := k m
  have b := a.fiber r
  exact b.trans ((related_iff d j).mp i m _ _ v)
    (b.trans (a.move (a.ctx.symm v) z) (b.symm ((related_iff d j).mp l m _ _ v)))

end Family
end Hstar.Observation.Completion.Reflection.FirstOrder
