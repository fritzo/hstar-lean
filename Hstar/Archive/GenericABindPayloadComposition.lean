module

public import Hstar.GenericABind.DynamicPayload
import Hstar.Head.Specialization
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.EquivFin
import Hstar.GenericABind.ChoiceClock

/-! A balanced retraction can be kept in the symbolic cover while
its payload variables are replaced by their own covers. This keeps
the original concrete costs, including any uses of the input by r. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation
open Observation.Behavior

private theorem Exposes.unjoin_duplicate {next last : Nat} {t : Expr 0} {h : Head}
    (run : Exposes next (.app (.app (.code .j) t) t) [] last h) :
    Exposes next t [] last h := by
  cases run with
  | app run =>
    cases run with
    | app run =>
      cases run with
      | jLeft run | jRight run => exact run
      | etaCode h _ => simp [arity] at h

private def DynamicPayloadCover.merge {ps : List PairChoice} {world : PairCodes}
    {a fuel next : Nat} {x : Expr 0} {c d : Code}
    (u : DynamicPayloadCover ps world a fuel next x c)
    (v : DynamicPayloadCover ps world a fuel next x d) :
    DynamicPayloadCover ps world a fuel next x (Code.join c d) :=
  (u.join v).transport (CostDemand.refl _ _) (fun _ _ run => run.unjoin_duplicate)

private def DynamicPayloadCover.wrap_choice {ps : List PairChoice} {world : PairCodes}
    {a fuel next : Nat} {t : Expr 0} {f : Code} (ha : a < next) (p : PairChoice)
    (w : DynamicPayloadCover ps (world.choose next p) a fuel (next + 1)
      (.app (.app t (.atom (.retract next))) (.atom (.sec next))) (.app (.app f p.codes.1) p.codes.2)) :
    DynamicPayloadCover ps world a fuel next (.app genericA t) (.app (.app f p.codes.1) p.codes.2) where
  count := w.count
  template := w.template
  payloads := w.payloads
  bound env := by simpa only [world.choose_agree p ha] using w.bound env
  retains := w.retains
  exposes i := by
    obtain ⟨mid, z, payload, fields, world', he, hl, hadm, hagree, hc⟩ := w.exposes i
    have he' : Exposes next (.app genericA t) [] mid ⟨z, some (.sec a), payload :: fields⟩ := by
      cases he with
      | app he =>
        cases he with
        | app he => exact .app (genericA_apply_head he)
    exact ⟨mid, z, payload, fields, world', he', hl, hadm,
      fun b hb => (hagree b (Nat.lt_succ_of_lt hb)).trans (world.choose_agree p hb), hc⟩

/-- A single symbolic cover for all choices retains the compiled call's
bounded demands. Each branch gets its own fresh pair assignment. -/
theorem DynamicPayloadCover.constructor_call {ps : List PairChoice} {world : PairCodes}
    {a fuel next : Nat} {t : Expr 0} {f : Code} (ha : a < next)
    (branches : ∀ p ∈ ps, Nonempty (DynamicPayloadCover ps (world.choose next p) a fuel (next + 1)
      (.app (.app t (.atom (.retract next))) (.atom (.sec next)))
      (.app (.app f p.codes.1) p.codes.2))) :
    Nonempty (DynamicPayloadCover ps world a fuel next (.app genericA t)
      (.app (.ofTerm (PairChoice.joinTerm ps)) f)) := by
  have hjoin : ∀ qs : List PairChoice,
      (∀ p ∈ qs, Nonempty (DynamicPayloadCover ps world a fuel next (.app genericA t)
        (.app (.app f p.codes.1) p.codes.2))) →
      Nonempty (DynamicPayloadCover ps world a fuel next (.app genericA t) (PairChoice.applyJoin qs f)) := by
    intro qs
    induction qs with
    | nil => intro _; exact ⟨DynamicPayloadCover.empty (CostDemand.refl _ _)⟩
    | cons p qs ih =>
      intro hs
      obtain ⟨u⟩ := hs p List.mem_cons_self
      obtain ⟨v⟩ := ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))
      exact ⟨u.merge v⟩
  obtain ⟨w⟩ := hjoin ps (fun p hp => (branches p hp).map (DynamicPayloadCover.wrap_choice ha p))
  exact ⟨w.transport (pair_choice_application_demand ps f (fuel - 1)) (fun _ _ h => h)⟩

theorem DynamicPayloadCover.retraction {ps : List PairChoice} {world : PairCodes}
    {a b fuel next : Nat} {x : Expr 0} {c : Code}
    (ha : a < next) (hx : LiveAt next x) (hadm : world.Admissible)
    (u : DynamicPayloadCover ps world b (fuel - 1) next x c)
    (children : ∀ i : Fin u.count,
      ∃ (mid : Nat) (z : List Nat) (p : Expr 0) (fields : List (Expr 0)) (world' : PairCodes),
        Exposes next x [] mid ⟨z, some (.sec b), p :: fields⟩ ∧ fields.length = z.length ∧
        (∀ label < next, world' label = world label) ∧
        Nonempty (DynamicPayloadCover ps world' a (fuel - 1) mid (p.round z) (u.payloads i))) :
    Nonempty (DynamicPayloadCover ps world a fuel next (.app (.atom (.retract b)) x) (.app (world b).1 c)) := by
  classical
  choose mid z p fields worlds exposed lens agrees covered using children
  let child (i : Fin u.count) := Classical.choice (covered i)
  let I := Σ i : Fin u.count, Fin (child i).count
  let enc : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let codes (k : Fin (Fintype.card I)) : Code :=
    let ij := enc.symm k
    (child ij.1).payloads ij.2
  let sub (i : Fin u.count) := (child i).template.rename (fun j => enc ⟨i, j⟩)
  refine ⟨⟨Fintype.card I, .app (.const (world b).1) (u.template.subst sub), codes, ?_, ?_, ?_⟩⟩
  · intro env
    change app (ofCode (world b).1) ((u.template.subst sub).eval env) ≤ _
    rw [HeadExpr.eval_subst]
    have hr := (app_mono le_rfl (u.bound (fun i => (sub i).eval env))).trans
      ((Algebra.admissible_iff _ _).mp (hadm b) (payloadJoin (fun i => (sub i).eval env)))
    apply hr.trans
    apply payloadJoin_le
    intro i
    have he := (child i).bound (fun j => env (enc ⟨i, j⟩))
    rw [agrees i a ha] at he
    change ((child i).template.rename (fun j => enc ⟨i, j⟩)).eval env ≤ _
    rw [HeadExpr.eval_rename]
    exact he.trans (app_mono le_rfl (payloadJoin_le (fun j => le_payloadJoin env _)))
  · change CostDemand (fuel - 1) (.app (world b).1 c)
      (.app (world b).1 ((u.template.subst sub).instantiate codes))
    apply CostDemand.app_arg (CostDemand.refl _ _)
    rw [HeadExpr.instantiate_subst]
    apply u.retains.trans
    apply CostDemand.eval
    intro i
    change CostDemand (fuel - 1 - 1) (u.payloads i)
      (((child i).template.rename (fun j => enc ⟨i, j⟩)).instantiate codes)
    rw [HeadExpr.instantiate_rename]
    have he : (fun j : Fin (child i).count => codes (enc ⟨i, j⟩)) = (child i).payloads := by
      funext j
      exact congrArg (fun ij : I => (child ij.1).payloads ij.2) (enc.symm_apply_apply ⟨i, j⟩)
    rw [he]
    exact (child i).retains
  · intro k
    let ij := enc.symm k
    let i := ij.1
    obtain ⟨last, bs, payload, fs, world', run, hlen, hadm', hagree, hcode⟩ :=
      (child i).exposes ij.2
    have hmid : next ≤ mid i := ((exposed i).live hx (.nil _)).advance
    refine ⟨last, bs, payload, fs, world', .app (.payload (exposed i) (lens i) run),
      hlen, hadm', ?_, hcode⟩
    intro label hl
    exact (hagree label (Nat.lt_of_lt_of_le hl hmid)).trans (agrees i label hl)

end Hstar.GenericABind
