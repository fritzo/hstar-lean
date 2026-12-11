module

public import Hstar.ObservationCompletion
import Hstar.ObservationContinuity
import Mathlib.Order.CompleteLattice.Basic
import Hstar.DataConstructors

/-!
# Constants completed by directed families of approximants

A completed constant, such as an oracle, is given by a directed family
`X : ι -> Behavior` of definable approximants. Terms over the constant are
`OTerm`s, built from behaviors, the constant, and application. A term means
the supremum, in the completed observation order, of its instances at the
approximants.

Finite-observation continuity makes this semantics compositional:
`osem_app_le` and `osem_fill_le` show that it is a precongruence. The
context lemma `osem_le_iff_contextual` identifies its order with
convergence in all contexts over the constant.
-/

@[expose] public noncomputable section

namespace Hstar.Observation

namespace Context

/-- The context `c` applied to `args`. -/
def withArgs (c : Context) : List Code → Context
  | [] => c
  | x :: xs => withArgs (.appLeft c x) xs

theorem fill_withArgs (c : Context) (args : List Code) (t : Code) :
    (c.withArgs args).fill t = (c.fill t).applyArgs args := by
  induction args generalizing c with
  | nil => rfl
  | cons x xs ih => exact ih (.appLeft c x)

end Context

namespace Behavior

theorem mem_traces_ofCode (t : Code) (args : List Code) :
    args ∈ (ofCode t).traces ↔ Probe t args := Iff.rfl

theorem mem_traces_app (b : Behavior) (c : Code) (args : List Code) :
    args ∈ (app b (ofCode c)).traces ↔ c :: args ∈ b.traces := by
  induction b using Quotient.inductionOn with | h t
  change Probe (.app t c) args ↔ Probe t (c :: args)
  simp only [Probe, succeeds_app, List.cons_append]

end Behavior

namespace Completion

open Behavior

theorem mem_iSup {ι : Sort*} (f : ι → Completion) (args : List Code) :
    args ∈ (⨆ i, f i).carrier ↔ ∃ i, args ∈ (f i).carrier := by
  change (∃ c ∈ Set.range f, args ∈ c.carrier) ↔ _
  simp only [Set.mem_range, exists_exists_eq_and]

theorem mem_embed (b : Behavior) (args : List Code) :
    args ∈ (embed b).carrier ↔ args ∈ b.traces := Iff.rfl

/-- Application preserves directed suprema in its argument: a definable
function observes a covered argument through one member of the family. -/
theorem embed_app_le_iSup {ι : Sort*} [Nonempty ι] {X : ι → Behavior}
    (hX : Directed (· ≤ ·) X) (g : Behavior) {y : Behavior}
    (hy : embed y ≤ ⨆ i, embed (X i)) : embed (app g y) ≤ ⨆ i, embed (app g (X i)) := by
  have hXi : ∀ i, X i = ofCode (X i).out := fun i => (Quotient.out_eq _).symm
  induction g using Quotient.inductionOn with | h g
  induction y using Quotient.inductionOn with | h y
  intro args ha
  let family : Set Code := Set.range fun i => (X i).out
  have hne : family.Nonempty := ⟨_, Classical.arbitrary ι, rfl⟩
  have hdir : ∀ b ∈ family, ∀ c ∈ family, ∃ d ∈ family, Less b d ∧ Less c d := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    obtain ⟨k, hik, hjk⟩ := hX i j
    rw [hXi i, hXi k] at hik
    rw [hXi j, hXi k] at hjk
    exact ⟨_, ⟨k, rfl⟩, hik, hjk⟩
  have hcover : ∀ args, Probe y args → ∃ b ∈ family, Probe b args := by
    intro args h
    obtain ⟨i, hi⟩ := (mem_iSup _ _).mp (hy h)
    rw [mem_embed, hXi i] at hi
    exact ⟨_, ⟨i, rfl⟩, hi⟩
  have hc : Converges (((Context.hole.appRight g).withArgs args).fill y) := by
    rw [Context.fill_withArgs]
    exact (converges_applyArgs _ _).mpr ha
  obtain ⟨_, ⟨i, rfl⟩, hb⟩ := context_profile_cover hne hdir hcover _ hc
  rw [Context.fill_withArgs, converges_applyArgs] at hb
  refine (mem_iSup _ _).mpr ⟨i, ?_⟩
  rw [mem_embed, hXi i]
  exact hb

end Completion

/-! ## Terms over a completed constant -/

/-- Terms built from behaviors, one completed constant, and application. -/
inductive OTerm where
  | const (b : Behavior)
  | oracle
  | app (f x : OTerm)

namespace OTerm

/-- The instance of a term at one approximant `o` of the constant. -/
def interp (o : Behavior) : OTerm → Behavior
  | const b => b
  | oracle => o
  | app f x => Behavior.app (interp o f) (interp o x)

theorem interp_mono {o o' : Behavior} (h : o ≤ o') (t : OTerm) : interp o t ≤ interp o' t := by
  induction t with
  | const b => exact le_rfl
  | oracle => exact h
  | app f x ihf ihx => exact Behavior.app_mono ihf ihx

/-- The term `t` applied to constant arguments. -/
def applyArgs (t : OTerm) : List Code → OTerm
  | [] => t
  | c :: cs => applyArgs (app t (const (Behavior.ofCode c))) cs

theorem mem_traces_applyArgs (o : Behavior) (t : OTerm) (args rest : List Code) :
    rest ∈ (interp o (t.applyArgs args)).traces ↔ args ++ rest ∈ (interp o t).traces := by
  induction args generalizing t with
  | nil => rfl
  | cons c cs ih =>
      rw [applyArgs, ih, List.cons_append]
      exact Behavior.mem_traces_app _ c _

/-- One-hole contexts over the completed constant. -/
inductive Ctx where
  | hole
  | appLeft (c : Ctx) (x : OTerm)
  | appRight (f : OTerm) (c : Ctx)

def Ctx.fill (t : OTerm) : Ctx → OTerm
  | .hole => t
  | .appLeft c x => app (fill t c) x
  | .appRight f c => app f (fill t c)

/-- Plugs `inner` into the hole of `outer`. -/
def Ctx.compose : Ctx → Ctx → Ctx
  | .hole, inner => inner
  | .appLeft c x, inner => .appLeft (compose c inner) x
  | .appRight f c, inner => .appRight f (compose c inner)

theorem Ctx.fill_compose (outer inner : Ctx) (t : OTerm) :
    (outer.compose inner).fill t = outer.fill (inner.fill t) := by
  induction outer with
  | hole => rfl
  | appLeft c x ih => exact congrArg (fun f => app f x) ih
  | appRight f c ih => exact congrArg (app f) ih

/-- The hole applied to constant arguments. -/
def Ctx.withArgs : List Code → Ctx
  | [] => .hole
  | c :: cs => (withArgs cs).compose (.appLeft .hole (const (Behavior.ofCode c)))

theorem Ctx.fill_withArgs (args : List Code) (t : OTerm) :
    (Ctx.withArgs args).fill t = t.applyArgs args := by
  induction args generalizing t with
  | nil => rfl
  | cons c cs ih => rw [Ctx.withArgs, Ctx.fill_compose, ih]; rfl

/-! ## The completed semantics -/

variable {ι : Sort*} {X : ι → Behavior}

/-- The meaning of a term: the supremum of its instances at the approximants. -/
def osem (X : ι → Behavior) (t : OTerm) : Completion :=
  ⨆ i, Completion.embed (interp (X i) t)

theorem embed_le_osem (X : ι → Behavior) (t : OTerm) (i : ι) :
    Completion.embed (interp (X i) t) ≤ osem X t :=
  le_iSup (fun i => Completion.embed (interp (X i) t)) i

theorem directed_interp (hX : Directed (· ≤ ·) X) (t : OTerm) :
    Directed (· ≤ ·) fun i => interp (X i) t :=
  Directed.mono_comp (· ≤ ·) (fun _ _ h => interp_mono h t) hX

@[simp] theorem osem_const [Nonempty ι] (b : Behavior) : osem X (const b) = Completion.embed b := by
  simp only [osem, interp, iSup_const]

/-- Application is monotone in the completed semantics. -/
theorem osem_app_le [Nonempty ι] (hX : Directed (· ≤ ·) X) {f f' x x' : OTerm}
    (hf : osem X f ≤ osem X f') (hx : osem X x ≤ osem X x') :
    osem X (app f x) ≤ osem X (app f' x') := by
  refine iSup_le fun i => ?_
  -- Replace the argument, then the function, then merge the two indices.
  have h1 := Completion.embed_app_le_iSup (directed_interp hX x') (interp (X i) f)
    ((embed_le_osem X x i).trans hx)
  refine h1.trans (iSup_le fun j => ?_)
  have h2 := Completion.embed_app_le_iSup (directed_interp hX f')
    (Behavior.box (interp (X j) x')) ((embed_le_osem X f i).trans hf)
  simp only [Behavior.box_apply] at h2
  refine h2.trans (iSup_le fun k => ?_)
  obtain ⟨l, hkl, hjl⟩ := hX k j
  refine le_trans ?_ (embed_le_osem X (app f' x') l)
  rw [Completion.embed_le_iff]
  exact Behavior.app_mono (interp_mono hkl f') (interp_mono hjl x')

theorem osem_app_congr [Nonempty ι] (hX : Directed (· ≤ ·) X) {f f' x x' : OTerm}
    (hf : osem X f = osem X f') (hx : osem X x = osem X x') :
    osem X (app f x) = osem X (app f' x') :=
  (osem_app_le hX hf.le hx.le).antisymm (osem_app_le hX hf.ge hx.ge)

theorem osem_app_const_const [Nonempty ι] (f x : Behavior) :
    osem X (app (const f) (const x)) = Completion.embed (Behavior.app f x) := by
  simp only [osem, interp, iSup_const]

/-- The completed semantics is a precongruence. -/
theorem osem_fill_le [Nonempty ι] (hX : Directed (· ≤ ·) X) {t u : OTerm} (h : osem X t ≤ osem X u)
    (c : Ctx) : osem X (c.fill t) ≤ osem X (c.fill u) := by
  induction c with
  | hole => exact h
  | appLeft c x ih => exact osem_app_le hX ih le_rfl
  | appRight f c ih => exact osem_app_le hX le_rfl ih

/-- Convergence of a term over the completed constant. -/
def Converges (X : ι → Behavior) (t : OTerm) : Prop := [] ∈ (osem X t).carrier

theorem converges_applyArgs (X : ι → Behavior) (t : OTerm) (args : List Code) :
    Converges X (t.applyArgs args) ↔ args ∈ (osem X t).carrier := by
  simp only [Converges, osem, Completion.mem_iSup, Completion.mem_embed,
    mem_traces_applyArgs, List.append_nil]

/-- The context lemma: the completed order is the contextual preorder of
terms over the completed constant. -/
theorem osem_le_iff_contextual [Nonempty ι] (hX : Directed (· ≤ ·) X) (t u : OTerm) :
    osem X t ≤ osem X u ↔
      ∀ c : Ctx, Converges X (c.fill t) → Converges X (c.fill u) := by
  constructor
  · intro h c ht
    exact osem_fill_le hX h c ht
  · intro h args ht
    have hc := h (Ctx.withArgs args)
    rw [Ctx.fill_withArgs, Ctx.fill_withArgs, converges_applyArgs, converges_applyArgs] at hc
    exact hc ht

/-! ## Joint completion of two constants -/

/-- Pack each pair of approximants into a Church pair. Terms in the joint
model project the two constants, so both can use the existing context and
transfer theorems. -/
def pairApprox {κ : Sort*} (X : ι → Behavior) (Y : κ → Behavior) (i : PProd ι κ) : Behavior :=
  Algebra.pair (X i.1) (Y i.2)

theorem directed_pairApprox {κ : Sort*} {Y : κ → Behavior}
    (hX : Directed (· ≤ ·) X) (hY : Directed (· ≤ ·) Y) :
    Directed (· ≤ ·) (pairApprox X Y) := by
  intro i j
  obtain ⟨k, hik, hjk⟩ := hX i.1 j.1
  obtain ⟨l, hil, hjl⟩ := hY i.2 j.2
  exact ⟨⟨k, l⟩, Behavior.app_mono (Behavior.app_mono le_rfl hik) hil,
    Behavior.app_mono (Behavior.app_mono le_rfl hjk) hjl⟩

/-- Project the first completed constant. -/
def oracleLeft : OTerm := .app .oracle (.const (Algebra.denote .k))

/-- Project the second completed constant. -/
def oracleRight : OTerm := .app .oracle (.const (Algebra.denote (.app .k .identity)))

/-- Replace each use of the completed constant by a term. -/
def replaceOracle (replacement : OTerm) : OTerm → OTerm
  | .const b => .const b
  | .oracle => replacement
  | .app f x => .app (replaceOracle replacement f) (replaceOracle replacement x)

theorem interp_replaceOracle (o : Behavior) (replacement t : OTerm) :
    interp o (replaceOracle replacement t) = interp (interp o replacement) t := by
  induction t with
  | const b => rfl
  | oracle => rfl
  | app f x hf hx => simp only [replaceOracle, interp, hf, hx]

theorem interp_oracleLeft (x y : Behavior) : interp (Algebra.pair x y) oracleLeft = x := by
  change Algebra.app (Algebra.pair x y) (Algebra.denote .k) = x
  rw [Algebra.pair, Algebra.pair_apply]
  exact Behavior.k_apply x y

theorem interp_oracleRight (x y : Behavior) : interp (Algebra.pair x y) oracleRight = y := by
  change Algebra.app (Algebra.pair x y) Behavior.falseSelector = y
  rw [Algebra.pair, Algebra.pair_apply]
  exact Behavior.falseSelector_apply x y

theorem osem_replaceOracleLeft {κ : Sort*} [Nonempty κ] (Y : κ → Behavior) (t : OTerm) :
    osem (pairApprox X Y) (replaceOracle oracleLeft t) = osem X t := by
  simp only [osem, interp_replaceOracle, pairApprox, interp_oracleLeft]
  apply le_antisymm
  · exact iSup_le fun i => le_iSup (fun j => Completion.embed (interp (X j) t)) i.1
  · refine iSup_le fun i => ?_
    exact le_iSup (fun j : PProd ι κ => Completion.embed (interp (X j.1) t))
      ⟨i, Classical.arbitrary κ⟩

theorem osem_replaceOracleRight {κ : Sort*} [Nonempty ι] (Y : κ → Behavior) (t : OTerm) :
    osem (pairApprox X Y) (replaceOracle oracleRight t) = osem Y t := by
  simp only [osem, interp_replaceOracle, pairApprox, interp_oracleRight]
  apply le_antisymm
  · exact iSup_le fun i => le_iSup (fun j => Completion.embed (interp (Y j) t)) i.2
  · refine iSup_le fun i => ?_
    exact le_iSup (fun j : PProd ι κ => Completion.embed (interp (Y j.2) t))
      ⟨Classical.arbitrary ι, i⟩

end OTerm

end Hstar.Observation
