module

public import Hstar.Oracle.EGraph
import Hstar.Oracle.SemisetOperations

/-! # Iterated quotation by boxing programs with an oracle parameter

At level zero a name contains free syntax for a pure behavior. Each
higher level contains a specified family of programs reconstructing the
previous level. The family is indexed by the same original spellings.
-/

@[expose] public noncomputable section

namespace Hstar.Semiset

open ClosedLambda Observation Observation.Behavior PlotkinFlat Quoting
open Completion (embed)

/-- The generator takes a spelling and then the comparison oracle. -/
def generator (r : Behavior) : Term := termOf
  (lam2 (cst r ⋆ (cst grow ⋆ v0 ⋆ v1)))

def program (r : Behavior) (t : Term) : Term := .app (generator r) (quoteTerm t)

/-- Build the syntax of the next program without inspecting its denotation. -/
def emit (r : Behavior) : Behavior := lam1 (
  cst (Algebra.denote .box) ⋆ (cst QAPP ⋆ cst (quote (generator r)) ⋆ (cst QQUOTE ⋆ v0)))

theorem emit_quote (r : Behavior) (t : Term) :
    app (emit r) (quote t) = box (quote (program r t)) := by
  have he (x : Behavior) : app (emit r) x =
      box (app (app QAPP (quote (generator r))) (app QQUOTE x)) := by unfold emit box; beta
  rw [he, QQUOTE_quote, QAPP_quote]
  rfl

/-- Each level is obtained by applying one pure map to the original name. -/
def render : Nat → Behavior
  | 0 => Plotkin.idB
  | n + 1 => box (emit (render n))

def level (n : Nat) (a : Behavior) : Completion := Completion.app (embed (render n)) (name a)

theorem render_spec {x : OTerm} {a : Behavior} (hx : sem x = name a) (n : Nat) :
    sem (.app (.const (render n)) x) = level n a := by
  rw [sem_app, hx, show sem (.const (render n)) = _ from OTerm.osem_const _]
  rfl

theorem level_zero (a : Behavior) : level 0 a = name a := by
  have hx : sem (seed (termOf a)) = name a := by rw [seed_spec, denote_termOf]
  refine (render_spec hx 0).symm.trans (Eq.trans ?_ hx)
  exact OTerm.osem_eq_of_forall_interp fun _ => Plotkin.id_app _

/-- Lifting a partial semiset requires no completion or equality test. -/
theorem render_pack {x : OTerm} {s : Set Term} (hx : sem x = pack s) (n : Nat) :
    sem (.app (.const (render (n + 1))) x) = pack (program (render n) '' s) := by
  have he : sem (.app (.const (render (n + 1))) x) = sem (.app x (.const (emit (render n)))) :=
    OTerm.osem_eq_of_forall_interp fun _ => box_apply _ _
  rw [he, sem_app, hx, show sem (.const (emit (render n))) = _ from OTerm.osem_const _, consume_pure]
  simp only [emit_quote]
  apply le_antisymm
  · exact iSup_le fun t => iSup_le fun ht => member_le ⟨t, ht, rfl⟩
  · refine iSup_le fun u => iSup_le fun hu => ?_
    obtain ⟨t, ht, rfl⟩ := hu
    exact le_iSup_of_le t (le_iSup_of_le ht le_rfl)

theorem level_succ (n : Nat) (a : Behavior) :
    level (n + 1) a = pack (program (render n) '' {t | Algebra.denote t = a}) := by
  have hx : sem (seed (termOf a)) = name a := by rw [seed_spec, denote_termOf]
  exact (render_spec hx _).symm.trans (render_pack hx n)

/-- Each member individually reconstructs the entire previous level. -/
theorem program_spec (n : Nat) (t : Term) :
    QLess.sem QLess.qlessTable (program (render n) t) = level n (Algebra.denote t) := by
  refine Eq.trans ?_ (render_spec (seed_spec t) n)
  apply OTerm.osem_eq_of_forall_interp
  intro o
  change app (app (Algebra.denote (generator _)) (Algebra.denote (quoteTerm t))) o =
    app (render n) (app (app grow o) (quote t))
  rw [generator, denote_termOf, denote_quoteTerm]
  beta

def execute : OTerm := QLess.prog (lam2 (cst EVAL ⋆ v0 ⋆ v1))

def lowerLevel (x : OTerm) : OTerm := .app x execute

theorem lowerLevel_partial {x : OTerm} {a : Behavior} {n : Nat} {s : Set Term}
    (hx : sem x = pack (program (render n) '' s)) (hs : s.Nonempty)
    (ha : ∀ t ∈ s, Algebra.denote t = a) : sem (lowerLevel x) = level n a := by
  have he (t : Term) : sem (.app execute (.const (quote t))) = QLess.sem QLess.qlessTable t := by
    apply OTerm.osem_eq_of_forall_interp
    intro o
    change app (app (lam2 (cst EVAL ⋆ v0 ⋆ v1)) o) (quote t) = app (Algebra.denote t) o
    rw [← EVAL_quote t]
    beta
  rw [lowerLevel, consume_term hx]
  apply le_antisymm
  · refine iSup_le fun u => iSup_le fun hu => ?_
    obtain ⟨t, ht, rfl⟩ := hu
    rw [he, program_spec, ha t ht]
  · obtain ⟨t, ht⟩ := hs
    refine le_iSup_of_le (program (render n) t) (le_iSup_of_le ⟨t, ht, rfl⟩ ?_)
    rw [he, program_spec, ha t ht]

theorem lowerLevel_spec {x : OTerm} {a : Behavior} {n : Nat} (hx : sem x = level (n + 1) a) :
    sem (lowerLevel x) = level n a :=
  lowerLevel_partial (hx.trans (level_succ n a)) ⟨termOf a, denote_termOf a⟩ (fun _ h => h)

/-- The argument in a generated application is the quoted original tree. -/
def recover : Behavior := lam1 (v0 ⋆ cst ⊥ ⋆ cst ⊥ ⋆ cst ⊥ ⋆ (cst kB ⋆ cst EVAL))

theorem recover_program (r : Behavior) (t : Term) :
    app recover (quote (program r t)) = quote t := by
  have he (x : Behavior) : app recover x = caseOf x ⊥ ⊥ ⊥ (app kB EVAL) := by
    unfold recover caseOf; beta
  rw [he, program, case_app, kB_apply, EVAL_quote, denote_quoteTerm]

/-- A pure operation on generated higher names. Each recovered tree is
reboxed separately, retaining all alternatives. -/
def recoverName (x : OTerm) : OTerm :=
  .app x (.const (Algebra.comp (Algebra.denote .box) recover))

theorem recoverName_spec {x : OTerm} {r : Behavior} {s : Set Term}
    (hx : sem x = pack (program r '' s)) : sem (recoverName x) = pack s := by
  rw [recoverName, sem_app, hx, show ∀ b, sem (.const b) = embed b from OTerm.osem_const,
    consume_pure]
  apply le_antisymm
  · refine iSup_le fun u => iSup_le fun hu => ?_
    obtain ⟨t, ht, rfl⟩ := hu
    rw [Behavior.comp_apply, recover_program]
    exact member_le ht
  · refine iSup_le fun t => iSup_le fun ht => le_iSup_of_le (program r t)
      (le_iSup_of_le ⟨t, ht, rfl⟩ ?_)
    rw [Behavior.comp_apply, recover_program]
    exact le_rfl

/-- The level is known statically. No comparison is needed to raise it. -/
def raiseLevel : Nat → OTerm → OTerm
  | 0, x => .app (.const (render 1)) x
  | n + 1, x => .app (.const (render (n + 2))) (recoverName x)

/-- A common unary index at all levels, even for incomplete E-classes. -/
def viewAt : Nat → Set Term → Completion
  | 0, s => pack s
  | n + 1, s => pack (program (render n) '' s)

theorem raiseLevel_partial {x : OTerm} {s : Set Term} {n : Nat} (hx : sem x = viewAt n s) :
    sem (raiseLevel n x) = viewAt (n + 1) s := by
  cases n with
  | zero => exact render_pack hx 0
  | succ n => exact render_pack (recoverName_spec hx) (n + 1)

theorem viewAt_le_iff (n : Nat) (s r : Set Term) : viewAt n s ≤ viewAt n r ↔ s ⊆ r := by
  cases n with
  | zero => exact pack_le_iff s r
  | succ n =>
    rw [viewAt, viewAt, pack_le_iff]
    refine ⟨fun h t ht => ?_, Set.image_mono⟩
    obtain ⟨u, hu, he⟩ := h ⟨t, ht, rfl⟩
    have heq := congrArg (fun v => app recover (quote v)) he
    simp only [recover_program] at heq
    exact Quoting.quote_injective heq ▸ hu

theorem viewAt_full (n : Nat) (a : Behavior) :
    viewAt n {t | Algebra.denote t = a} = level n a := by
  cases n with
  | zero => exact (level_zero a).symm
  | succ n => exact (level_succ n a).symm

theorem raiseLevel_spec {x : OTerm} {a : Behavior} {n : Nat} (hx : sem x = level n a) :
    sem (raiseLevel n x) = level (n + 1) a := by
  exact (raiseLevel_partial (hx.trans (viewAt_full n a).symm)).trans (viewAt_full _ _)

theorem lower_raise {x : OTerm} {a : Behavior} {n : Nat} (hx : sem x = level n a) :
    sem (lowerLevel (raiseLevel n x)) = sem x :=
  (lowerLevel_spec (raiseLevel_spec hx)).trans hx.symm

theorem raise_lower {x : OTerm} {a : Behavior} {n : Nat} (hx : sem x = level (n + 1) a) :
    sem (raiseLevel n (lowerLevel x)) = sem x :=
  (raiseLevel_spec (lowerLevel_spec hx)).trans hx.symm

/-- Membership at any quotation level uses just the original E-graph lookup. -/
theorem lookup_level {α : Type} (g : EGraph α) {value : α → Behavior} (h : g.Sound value)
    (n : Nat) (i : α) (t : Term) :
    viewAt n {t} ≤ viewAt n ((g.index h).spellings i) ↔ g.lookup t = some i := by
  rw [viewAt_le_iff, Set.singleton_subset_iff]
  rfl

/-- An inhabited E-class can be replayed without ever completing the E-graph. -/
theorem lowerLevel_eClass {α : Type} (g : EGraph α) {value : α → Behavior} (h : g.Sound value)
    {i : α} {t : Term} (ht : g.lookup t = some i) {n : Nat} {x : OTerm}
    (hx : sem x = viewAt (n + 1) ((g.index h).spellings i)) :
    sem (lowerLevel x) = level n (value i) :=
  lowerLevel_partial hx ⟨t, ht⟩ fun _ hu => g.lookup_sound h hu

end Hstar.Semiset
