module

public import Hstar.Oracle.OpenLift

/-! # Pure closed realizations of all seeds and ground expressions -/

@[expose] public section
namespace Hstar.Observation.Completion.Cut.OpenModel
open Ground

def FiniteTerm (x : Completion) := ∃ t : Hstar.Term, embed (Algebra.denote t) = x

theorem finite_embed (b : Behavior) : FiniteTerm (embed b) :=
  ⟨ClosedLambda.termOf b, congrArg embed (ClosedLambda.denote_termOf b)⟩

theorem finite_ground (x : Ground.Term) : FiniteTerm (eval frame x) := by
  induction x using Quotient.inductionOn with
  | _ x =>
    change FiniteTerm (Ground.read frame x)
    suffices h : ∃ b, embed b = Ground.read frame x by
      obtain ⟨b,hb⟩ := h
      rw [← hb]
      exact finite_embed _
    induction x with
    | ident | first | rest | lit =>
      simp only [Ground.read, frame, hd, tl, tag, pair, numeral, app_embed]
      exact ⟨_,rfl⟩
    | hd x ih | tl x ih | wrap x ih =>
      obtain ⟨b,hb⟩ := ih
      rw [Ground.read, ← hb]
      simp only [frame, hd, tl, wrap, comp, numeral, app_embed]
      exact ⟨_,rfl⟩
    | pair x y i j | dot x y i j | push x y i j | node x y i j =>
      obtain ⟨a,ha⟩ := i
      obtain ⟨b,hb⟩ := j
      rw [Ground.read, ← ha, ← hb]
      simp only [frame, pair, node, push, comp, numeral, app_embed]
      exact ⟨_,rfl⟩

set_option maxHeartbeats 600000 in
-- Normalize all 43 templates, including the expanded substitution and induction terms.
theorem finite_seed (l : Label) : FiniteTerm (library.seed l) := by
  cases l
  case' adj b => cases b
  case' inst b => cases b
  case' counit b => cases b
  all_goals
    simp only [library, Ground.rule, Clause.pack, packet, List.foldr_cons,
    List.foldr_nil, need, done, raw, ctx, lookup, fits, seq, Frame.empty, Frame.extend,
    Frame.collect, Frame.progress, Frame.suc, Frame.mul, Frame.add, Frame.row, Frame.zero,
    Frame.allNat, Frame.all, Frame.num, Frame.eq, Frame.ann, Frame.unit, Frame.deny, Frame.imp,
    Frame.neg, Frame.both, Frame.bot, Frame.inst, Frame.insert, Frame.liftEnv, Frame.shift,
    Frame.quant, Bool.false_eq_true, ↓reduceIte, lifted, frame, point, pushCode, nodeCode,
    wrapCode, push, hd, tl, comp,
    tag, pair, numeral, app_embed]
    apply finite_embed

end Hstar.Observation.Completion.Cut.OpenModel
