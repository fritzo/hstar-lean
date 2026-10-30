module

public import Hstar.TreeDecorationCode
public import Hstar.CutNormalization

/-!
# Finite codes for normalization certificates

Each recursive decoding call consumes a strict subtree of the input code.
The source program and pending arguments may grow. They are checked
indices, rather than a termination measure or an admission oracle.
-/

@[expose] public section

namespace Hstar.TreeCode

mutual

def normalization {n : Nat} {t : CutProgram n} {args : List (CutProgram n)} :
    CutNormalization t args → QuotedTree
  | .bot _ => tag 0
  | .top _ => tag 1
  | .var _ hs => tag 2 (normalizations hs)
  | .app h => tag 3 (normalization h)
  | .lam h => tag 4 (normalization h)
  | .beta h => tag 5 (normalization h)
  | .kon h => tag 6 (normalization h)
  | .drop h => tag 7 (normalization h)
  | .join h k => tag 8 (.node (normalization h) (normalization k))
  | .project (t := source) (args := pending) h d ds =>
    tag 9 (.node (program source) (.node (list program pending)
      (.node (normalization h) (.node (decoration d) (decorations ds)))))
  | .arrowApply a _ h => tag 10 (.node (list projection a) (normalization h))
  | .ignorePartial zs _ h _ => tag 11 (.node (list program zs) (normalization h))
  | .ignoreFull (args := rest) zs front _ _ h =>
    tag 12 (.node (list program zs) (.node (list program front) (.node (list program rest) (normalization h))))

def normalizations {n : Nat} {args : List (CutProgram n)} : CutNormalizations args → QuotedTree
  | .nil => .leaf
  | .cons h hs => .node (normalization h) (normalizations hs)

end

mutual

def getNormalization {n : Nat} (t : CutProgram n) (args : List (CutProgram n)) :
    QuotedTree → Option (CutNormalization t args)
  | .leaf => none
  | .node k payload => match getNat k, t, args, payload with
    | some 0, .bot, args, _ => some (.bot args)
    | some 1, .top, args, _ => some (.top args)
    | some 2, .var v, args, hs => .var v <$> getNormalizations args hs
    | some 3, .app f x, args, h => .app <$> getNormalization f (x :: args) h
    | some 4, .lam b, [], h => .lam <$> getNormalization b [] h
    | some 5, .lam b, x :: args, h => .beta <$> getNormalization (b.substZero x) args h
    | some 6, .kon b, [], h => .kon <$> getNormalization b [] h
    | some 7, .kon b, _ :: args, h => .drop <$> getNormalization b args h
    | some 8, .join f g, args, .node h k => do
      return .join (← getNormalization f args h) (← getNormalization g args k)
    | some 9, target, rest, .node source (.node pending (.node h (.node d ds))) => do
      let source ← getProgram n source
      let pending ← getList (getProgram n) pending
      return .project (← getNormalization source pending h)
        (← getDecoration source target d) (← getDecorations pending rest ds)
    | some 10, .cut (.arrow a b) f, x :: args, .node chain h =>
      (getList getProjection chain).bind fun chain =>
      if he : MaskChain.projection chain = a then by
        subst a
        exact .arrowApply chain b <$> getNormalization (.cut b (.app f (CutProgram.chain chain x))) args h
      else none
    | some 11, .cut p f, args, .node zeros h =>
      (getList (getProgram n) zeros).bind fun zeros =>
      if hp : p = .botMask zeros.length then by
        subst p
        exact if hz : zeros.all CutProgram.isZero = true then
          if hl : args.length ≤ zeros.length then
            (fun h => CutNormalization.ignorePartial zeros (List.all_eq_true.mp hz) h hl) <$>
              getNormalization (f.apps zeros) [] h
          else none
        else none
      else none
    | some 12, .cut p f, args, .node zeros (.node front (.node rest h)) => do
      let zeros ← getList (getProgram n) zeros
      let front ← getList (getProgram n) front
      let rest ← getList (getProgram n) rest
      return ← (if hp : p = .botMask zeros.length then by
        subst p
        exact if hz : zeros.all CutProgram.isZero = true then
          if hl : front.length = zeros.length then
            if he : front ++ rest = args then by
              subst args
              exact CutNormalization.ignoreFull zeros front (List.all_eq_true.mp hz) hl <$>
                getNormalization (f.apps zeros) rest h
            else none
          else none
        else none
      else none)
    | _, _, _, _ => none
termination_by code => sizeOf code
decreasing_by all_goals simp_wf; omega

def getNormalizations {n : Nat} : (args : List (CutProgram n)) → QuotedTree → Option (CutNormalizations args)
  | [], .leaf => some .nil
  | t :: args, .node h hs => do
    return .cons (← getNormalization t [] h) (← getNormalizations args hs)
  | _, _ => none
termination_by _args code => sizeOf code
decreasing_by all_goals simp_wf; omega

end

mutual

theorem getNormalization_normalization {n : Nat} {t : CutProgram n} {args : List (CutProgram n)}
    (h : CutNormalization t args) : getNormalization t args (normalization h) = some h :=
  match h with
  | .bot args => by simp [normalization, tag, getNormalization, getNat_nat]
  | .top args => by simp [normalization, tag, getNormalization, getNat_nat]
  | .var v hs => by
    simp only [normalization, tag, getNormalization, getNat_nat, getNormalizations_normalizations hs]
    rfl
  | .app h => by
    simp only [normalization, tag, getNormalization, getNat_nat, getNormalization_normalization h]
    rfl
  | .lam h => by
    simp only [normalization, tag, getNormalization, getNat_nat, getNormalization_normalization h]
    rfl
  | .beta h => by
    simp only [normalization, tag, getNormalization, getNat_nat, getNormalization_normalization h]
    rfl
  | .kon h => by
    simp only [normalization, tag, getNormalization, getNat_nat, getNormalization_normalization h]
    rfl
  | .drop h => by
    simp only [normalization, tag, getNormalization, getNat_nat, getNormalization_normalization h]
    rfl
  | .join h k => by
    simp only [normalization, tag, getNormalization, getNat_nat, getNormalization_normalization h,
      getNormalization_normalization k]
    rfl
  | .project h d ds => by
    simp only [normalization, tag, getNormalization, getNat_nat, getProgram_program,
      getList_list program _ getProgram_program, Option.bind_eq_bind, Option.bind_some,
      getNormalization_normalization h, getDecoration_decoration d, getDecorations_decorations ds]
    rfl
  | .arrowApply a b h => by
    simp only [normalization, tag, getNormalization, getNat_nat,
      getList_list projection _ getProjection_projection]
    simp only [Option.bind_some, ↓reduceDIte, getNormalization_normalization h]
    rfl
  | .ignorePartial zs hz h hl => by
    have hz' := List.all_eq_true.mpr hz
    simp only [normalization, tag, getNormalization, getNat_nat,
      getList_list program _ getProgram_program]
    simp only [Option.bind_some, ↓reduceDIte, hz', hl, getNormalization_normalization h]
    rfl
  | .ignoreFull zs front hz hlen h => by
    have hz' := List.all_eq_true.mpr hz
    simp only [normalization, tag, getNormalization, getNat_nat,
      getList_list program _ getProgram_program, Option.bind_eq_bind, Option.bind_some,
      ↓reduceDIte, hz', hlen, getNormalization_normalization h]
    rfl

theorem getNormalizations_normalizations {n : Nat} {args : List (CutProgram n)}
    (hs : CutNormalizations args) : getNormalizations args (normalizations hs) = some hs :=
  match hs with
  | .nil => by simp [normalizations, getNormalizations]
  | .cons h hs => by
    simp only [normalizations, getNormalizations, getNormalization_normalization h,
      getNormalizations_normalizations hs]
    rfl

end

end Hstar.TreeCode
