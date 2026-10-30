module

public import Hstar.TreeCode
public import Hstar.CutDecoration

/-!
# Checking finite projection-decoration certificates

The decoder checks the source and target indices syntactically. Every
accepted code therefore carries a genuine decoration derivation, and
encoding an existing derivation is accepted without changing its data.
-/

@[expose] public section

namespace Hstar.TreeCode

def decoration {n : Nat} {t u : CutProgram n} : CutDecoration t u → QuotedTree
  | .var _ => tag 0
  | .bot => tag 1
  | .top => tag 2
  | .app f x => tag 3 (.node (decoration f) (decoration x))
  | .join f x => tag 4 (.node (decoration f) (decoration x))
  | .lam b => tag 5 (decoration b)
  | .kon b => tag 6 (decoration b)
  | .cut _ b => tag 7 (decoration b)
  | .mask _ b => tag 8 (decoration b)

def getDecoration {n : Nat} (t u : CutProgram n) : QuotedTree → Option (CutDecoration t u)
  | .leaf => none
  | .node k payload => match getNat k, t, u, payload with
    | some 0, .var v, .var w, _ =>
      if h : v = w then by subst w; exact some (.var v) else none
    | some 1, .bot, .bot, _ => some .bot
    | some 2, .top, .top, _ => some .top
    | some 3, .app f x, .app g y, .node df dx => do
      return .app (← getDecoration f g df) (← getDecoration x y dx)
    | some 4, .join f x, .join g y, .node df dx => do
      return .join (← getDecoration f g df) (← getDecoration x y dx)
    | some 5, .lam b, .lam c, d => .lam <$> getDecoration b c d
    | some 6, .kon b, .kon c, d => .kon <$> getDecoration b c d
    | some 7, .cut p b, .cut q c, d =>
      if h : p = q then by
        subst q
        exact .cut p <$> getDecoration b c d
      else none
    | some 8, b, .cut p c, d => .mask p <$> getDecoration b c d
    | _, _, _, _ => none
termination_by code => sizeOf code
decreasing_by all_goals simp_wf; omega

theorem getDecoration_decoration {n : Nat} {t u : CutProgram n} (d : CutDecoration t u) :
    getDecoration t u (decoration d) = some d :=
  match d with
  | .var _ => by simp [decoration, tag, getDecoration, getNat_nat]
  | .bot => by simp [decoration, tag, getDecoration, getNat_nat]
  | .top => by simp [decoration, tag, getDecoration, getNat_nat]
  | .app f x => by
    have hf := getDecoration_decoration f
    have hx := getDecoration_decoration x
    simp only [decoration, tag, getDecoration, getNat_nat, hf, hx]
    rfl
  | .join f x => by
    have hf := getDecoration_decoration f
    have hx := getDecoration_decoration x
    simp only [decoration, tag, getDecoration, getNat_nat, hf, hx]
    rfl
  | .lam b => by
    have hb := getDecoration_decoration b
    simp only [decoration, tag, getDecoration, getNat_nat, hb]
    rfl
  | .kon b => by
    have hb := getDecoration_decoration b
    simp only [decoration, tag, getDecoration, getNat_nat, hb]
    rfl
  | .cut p b => by
    have hb := getDecoration_decoration b
    simp only [decoration, tag, getDecoration, getNat_nat, ↓reduceDIte, hb]
    rfl
  | .mask p b => by
    have hb := getDecoration_decoration b
    simp only [decoration, tag, getDecoration, getNat_nat, hb]
    rfl

def decorations {n : Nat} {ts us : List (CutProgram n)} : CutDecorations ts us → QuotedTree
  | .nil => .leaf
  | .cons d ds => .node (decoration d) (decorations ds)

def getDecorations {n : Nat} : (ts us : List (CutProgram n)) → QuotedTree → Option (CutDecorations ts us)
  | [], [], .leaf => some .nil
  | t :: ts, u :: us, .node d ds => do
    return .cons (← getDecoration t u d) (← getDecorations ts us ds)
  | _, _, _ => none

theorem getDecorations_decorations {n : Nat} {ts us : List (CutProgram n)}
    (ds : CutDecorations ts us) : getDecorations ts us (decorations ds) = some ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [decorations, getDecorations, getDecoration_decoration, ih]
    rfl

end Hstar.TreeCode
