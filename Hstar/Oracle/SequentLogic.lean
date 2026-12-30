module

public import Hstar.Oracle.SequentFrame

/-! # Classical implication and guarded quantifiers from nine clauses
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
local notation "fail" => absurdQ U
local notation "pack" => repack U
local notation "Q" => Cell U

def arrow (p q : Q) := (p.meet q.neg).neg

theorem arrow_pull (p q : Q) (t : U) :
    (arrow p q).pull t = arrow (p.pull t) (q.pull t) := by
  simp only [arrow,neg_pull,Cell.meet_pull]

namespace Core
variable {r : Cell U → Cell U → Prop} (c : Core r) {p q t u : Cell U}
include c

theorem exchange (h : r (p.meet q) t) : r (q.meet p) t :=
  c.trans (c.pair (c.right _ _) (c.left _ _)) h

theorem meetMono (h : r p t) (k : r q u) : r (p.meet q) (t.meet u) :=
  c.pair (c.trans (c.left _ _) h) (c.trans (c.right _ _) k)

theorem negation (p q : Q) : r p q.neg ↔ r (p.meet q) fail := by
  have step : r p q.neg ↔ r ((p.pull tl).meet (q.pull tl)) fail := by
    rw [← challenge_neg q]
    exact c.fresh p q.rank (comp K q.body)
  rw [step,← Cell.meet_pull]
  constructor
  · intro h
    have k := c.pull h ((B).push I I)
    rw [Cell.pull_pull,show comp tl ((B).push I I) = I from (B).snd _ _,
      pull_id,fail_pull] at k
    exact k
  intro h
  have k := c.pull h tl
  rwa [fail_pull] at k

theorem clash (p : Q) : r (p.neg.meet p) fail := (c.negation _ _).mp (c.refl _)

theorem contra (h : r p q) : r q.neg p.neg :=
  (c.negation _ _).mpr (c.trans (c.meetMono (c.refl _) h) (c.clash _))

theorem twice (p : Q) : r p p.neg.neg :=
  (c.negation _ _).mpr (c.exchange (c.clash _))

theorem stableStep (n : (layout U).Label) (f : U) :
    let a : Q := ⟨(layout U).bind n,f⟩
    r a.neg.neg a := by
  let a : Q := ⟨(layout U).bind n,f⟩
  have h := (c.fresh a n f).mp (c.refl _)
  have h' := (c.negation _ _).mpr (c.exchange h)
  apply (c.fresh a.neg.neg n f).mpr
  rw [neg_pull,neg_pull]
  exact c.trans (c.meetMono (c.refl _) h') (c.clash _)

theorem stable (p : Q) : r p.neg.neg p := by
  obtain ⟨n,f⟩ := p
  rcases c.other n with rfl | ⟨m,rfl⟩ | h
  · exact c.equation f
  · exact c.stableStep m f
  · exact h f

theorem explode (p : Q) : r fail p :=
  c.trans ((c.negation _ _).mpr (c.left _ _)) (c.stable p)

theorem reductio (h : r (p.meet q.neg) fail) : r p q :=
  c.trans ((c.negation _ _).mpr h) (c.stable q)

theorem residuate (p q t : Q) : r p (arrow q t) ↔ r (p.meet q) t := by
  rw [arrow,c.negation]
  constructor
  · intro h
    apply c.reductio
    have l := c.left (p.meet q) t.neg
    exact c.trans (c.pair (c.trans l (c.left _ _))
      (c.pair (c.trans l (c.right _ _)) (c.right _ _))) h
  intro h
  have k := c.right p (q.meet t.neg)
  exact c.trans (c.pair (c.trans k (c.right _ _))
    (c.trans (c.pair (c.left _ _) (c.trans k (c.left _ _))) h)) (c.clash _)

theorem introArrow (h : r (p.meet q) t) : r p (arrow q t) :=
  (c.residuate _ _ _).mpr h

theorem useArrow (h : r p (arrow q t)) (k : r p q) : r p t :=
  c.trans (c.pair (c.refl _) k) ((c.residuate _ _ _).mp h)

end Core

def bound (g p : Q) := (arrow (g.pull hd) p).all

theorem bound_pull (g p : Q) (t : U) :
    (bound g p).pull t = bound g (p.pull ((B).lift t)) := by
  have e : comp hd ((B).lift t) = hd := (B).fst _ _
  rw [bound,Cell.all_pull,arrow_pull,Cell.pull_pull,e]
  rfl

namespace Core
variable {r : Cell U → Cell U → Prop} (c : Core r) {p q t g : Cell U}
include c

theorem universal (p q : Q) : r p q.all ↔ r (p.pull tl) (q.pull pack) := by
  have h : r p q.all ↔ r ((p.pull tl).meet (challenge q.neg.rank q.all.body)) fail :=
    c.fresh p _ _
  rw [h,challenge_all,← c.negation]
  exact ⟨fun a => c.trans a (c.stable _),fun a => c.trans a (c.twice _)⟩

theorem generalizeAll (h : r (p.pull tl) q) : r p q.all := by
  have k := c.pull h pack
  rw [Cell.pull_pull,show comp tl pack = tl from (B).snd _ _] at k
  exact (c.universal p q).mpr k

theorem atTerm (h : r p q.all) (x : U) : r p (q.pull ((B).plug x)) := by
  have u := c.pull ((c.universal _ _).mp h) ((B).plug x)
  have one : comp tl ((B).plug x) = I := (B).snd _ _
  have two : comp pack ((B).plug x) = (B).plug x := by
    change (B).dot ((B).push hd tl) ((B).push x I) = (B).push x I
    rw [(B).push_dot,(B).hd_push,(B).tl_push]
  rwa [Cell.pull_pull,one,pull_id,Cell.pull_pull,two] at u

theorem limit (p g q : Q) :
    r p (bound g q) ↔ r ((p.pull tl).meet (g.pull hd)) (q.pull pack) := by
  rw [bound,c.universal,arrow_pull,Cell.pull_pull,
    show comp hd pack = hd from (B).fst _ _,c.residuate]

theorem generalizeBound (h : r ((g.pull hd).meet (p.pull tl)) q) : r p (bound g q) :=
  c.generalizeAll (c.introArrow (c.exchange h))

theorem specializeBound (h : r p (bound g q)) {x : U} (a : r p (g.pull x)) :
    r p (q.pull ((B).plug x)) := by
  have k := c.atTerm h x
  rw [arrow_pull,Cell.pull_pull,show comp hd ((B).plug x) = x from (B).fst _ _] at k
  exact c.useArrow k a

theorem distribute (h : r p (bound g (arrow q t))) (k : r p (bound g q)) :
    r p (bound g t) := by
  rw [c.limit,arrow_pull] at h
  exact (c.limit _ _ _).mpr (c.useArrow h ((c.limit _ _ _).mp k))

theorem vacuous (h : r p q) (g : Q) : r p (bound g (q.pull tl)) :=
  c.generalizeBound (c.trans (c.right _ _) (c.pull h tl))

end Core

end Hstar.Observation.Completion.Reflection.Sequent
