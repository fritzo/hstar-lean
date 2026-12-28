module

public import Hstar.Oracle.CutCalculus

/-! # Comprehension derived from upper bounds and single-row witnesses -/

@[expose] public section
namespace Hstar.Observation.Completion.Cut
open Raw
variable {Γ : Context} {p q r : Raw}

def Seq.applyImp (d : Seq Γ r (p.imp q)) (a : Seq Γ r p) : Seq Γ r q :=
  .trans (.join (.refl _) a) (.uncurry d)

def Seq.implies (d : Seq Γ p q) : Seq Γ .unit (p.imp q) :=
  .curry (.trans (.right _ _) d)

def constraints (p : Raw) := allNat ((ins (ins p)).imp ((var 1).ap (var 0)))

theorem constraints_shift (p : Raw) :
    ext p.collect = (constraints p).bind.ap (var 0) := by
  unfold ext collect shift
  rw [ren, ren_as_sub, sub_allNat, sub_imp, sub_ren]
  unfold constraints ins
  rw [ren_as_sub (p.ren _), sub_ren]
  have e : liftSub (var ∘ up Nat.succ) ∘ up Nat.succ =
      (var ∘ up Nat.succ) ∘ up Nat.succ := by
    funext i
    cases i <;> rfl
  rw [e]
  rfl

theorem constraints_inst (p : Raw) :
    ((ins (ins p)).imp ((var 1).ap (var 0))).inst (var 1) =
      p.shift.imp ((var 0).ap (var 1)) := by
  rw [inst, sub_imp, ins, ins, sub_ren, sub_ren, shift, ren_as_sub]
  have e : (plug (var 1) ∘ up Nat.succ) ∘ up Nat.succ = var ∘ Nat.succ := by
    funext i
    cases i <;> rfl
  rw [e]
  rfl

theorem constraints_row (p : Raw) :
    (constraints p).inst (row (var 0)) =
      allNat ((ins p).imp (diff (var 1) (var 0))) := by
  rw [inst, constraints, sub_allNat, sub_imp, ins, sub_ren]
  have e : liftSub (plug (row (var 0))) ∘ up Nat.succ = var := by
    funext i
    cases i <;> rfl
  rw [e, sub_id]
  rfl

def Seq.betaR (p : Raw) : Seq (true :: Γ) p (ext p.collect) := by
  rw [constraints_shift]
  apply Seq.bound
  let a : Fits (false :: true :: Γ) true (var 1) := .var 1 true rfl
  have d : Seq (false :: true :: Γ) (constraints p)
      (p.shift.imp ((var 0).ap (var 1))) := by
    rw [← constraints_inst]
    exact .inst _ a
  exact .applyImp (.trans (.right _ _) d) (.left _ _)

def Seq.betaL (p : Raw) : Seq (true :: Γ) (ext p.collect) p := by
  rw [constraints_shift]
  have d : Seq (true :: Γ) (deny p) ((constraints p).inst (row (var 0))) := by
    rw [constraints_row]
    exact .adj (b := true) (.curry (.apart p))
  have t : Seq (true :: Γ) ((constraints p).bind.ap (var 0))
      (deny (deny p)) :=
    .curry (.trans (.applyImp (.trans (.left _ _) (.probe _ _))
      (.trans (.right _ _) d)) .diagonal)
  exact .trans t (.classical p)

def agrees (p : Raw) :=
  allNat (((ext (var 0)).imp (ins p)).both ((ins p).imp (ext (var 0))))

theorem agrees_inst (p : Raw) : (agrees p).inst p.collect =
    allNat (((ext p.collect).imp p).both (p.imp (ext p.collect))) := by
  have e : liftSub (plug p.collect) ∘ up Nat.succ = var := by
    funext i
    cases i <;> rfl
  simp only [inst, agrees, sub_allNat, sub_both, sub_imp, ins, sub_ren, e, sub_id, ext,
    sub, sub_shift, plug, liftSub]

/-- Existential comprehension, including bodies with further cuts. -/
def Seq.comprehend (p : Raw) : Seq Γ .unit (deny (all (deny (agrees p)))) := by
  have step : Seq Γ .unit ((agrees p).inst p.collect) := by
    rw [agrees_inst]
    exact .adj (b := true) (.trans (.high _)
      (.join (.implies (.betaL _)) (.implies (.betaR _))))
  have h : Seq Γ (all (deny (agrees p))) ((deny (agrees p)).inst p.collect) :=
    .inst _ (.collect p)
  rw [Raw.inst, deny, sub_imp] at h
  exact .curry (.applyImp (.trans (.right _ _) h) (.trans (.left _ _) step))

end Hstar.Observation.Completion.Cut
