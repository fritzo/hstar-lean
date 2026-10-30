module

public import Hstar.NormalComputation
public import Hstar.LambdaErasure

/-!
# BOT erasure preserves finite normalization certificates

The procedure follows the original complete computation, including beta
substitution, joins, pending arguments, and bodies under binders. It
returns a new finite computation certificate, not just semantic equality
with an unspecified normal form.
-/

@[expose] public section

namespace Hstar

open LambdaKappa (Erases ErasedArgs)

mutual

def NormalComputation.erase {n : Nat} {t : LambdaKappa n} {args : List (LambdaKappa n)}
    {b : Bohm n} (h : NormalComputation t args b) :
    (u : LambdaKappa n) → (rest : List (LambdaKappa n)) →
      Erases t u → ErasedArgs args rest → (c : Bohm n) × NormalComputation u rest c :=
  match h with
  | .bot _ => fun _ rest he _ => by
    cases he with
    | bot => exact ⟨.bot, .bot rest⟩
  | .top _ => fun _ rest he _ => by
    cases he with
    | bot => exact ⟨.bot, .bot rest⟩
    | top => exact ⟨.top, .top rest⟩
  | .var v hs => fun _ rest he ha => by
    cases he with
    | bot => exact ⟨.bot, .bot rest⟩
    | var =>
      obtain ⟨bs, hb⟩ := NormalComputations.erase hs _ ha
      exact ⟨.head v bs, .var v hb⟩
  | .app hf => fun _ rest he ha => by
    cases he with
    | bot => exact ⟨.bot, .bot rest⟩
    | app ef ex =>
      obtain ⟨c, hc⟩ := NormalComputation.erase hf _ _ ef (.cons ex ha)
      exact ⟨c, .app hc⟩
  | .lam hb => fun _ rest he ha => by
    cases he with
    | bot => exact ⟨.bot, .bot rest⟩
    | lam eb =>
      cases ha with
      | nil =>
        obtain ⟨c, hc⟩ := NormalComputation.erase hb _ _ eb .nil
        exact ⟨.lam c, .lam hc⟩
  | .beta hb => fun _ rest he ha => by
    cases he with
    | bot => exact ⟨.bot, .bot rest⟩
    | lam eb =>
      cases ha with
      | cons ex es =>
        obtain ⟨c, hc⟩ := NormalComputation.erase hb _ _ (Erases.substZero eb ex) es
        exact ⟨c, .beta hc⟩
  | .kon hb => fun _ rest he ha => by
    cases he with
    | bot => exact ⟨.bot, .bot rest⟩
    | kon eb =>
      cases ha with
      | nil =>
        obtain ⟨c, hc⟩ := NormalComputation.erase hb _ _ eb .nil
        exact ⟨.kon c, .kon hc⟩
  | .drop hb => fun _ rest he ha => by
    cases he with
    | bot => exact ⟨.bot, .bot rest⟩
    | kon eb =>
      cases ha with
      | cons _ es =>
        obtain ⟨c, hc⟩ := NormalComputation.erase hb _ _ eb es
        exact ⟨c, .drop hc⟩
  | .join hf hg => fun _ rest he ha => by
    cases he with
    | bot => exact ⟨.bot, .bot rest⟩
    | join ef eg =>
      obtain ⟨a, hc⟩ := NormalComputation.erase hf _ _ ef ha
      obtain ⟨b, hd⟩ := NormalComputation.erase hg _ _ eg ha
      exact ⟨.join a b, .join hc hd⟩

def NormalComputations.erase {n : Nat} {args : List (LambdaKappa n)} {bs : BohmArgs n}
    (h : NormalComputations args bs) : (rest : List (LambdaKappa n)) →
      ErasedArgs args rest → (cs : BohmArgs n) × NormalComputations rest cs :=
  match h with
  | .nil => fun _ he => by
    cases he with
    | nil => exact ⟨.nil, .nil⟩
  | .cons h hs => fun _ he => by
    cases he with
    | cons et es =>
      obtain ⟨c, hc⟩ := NormalComputation.erase h _ _ et .nil
      obtain ⟨cs, hd⟩ := NormalComputations.erase hs _ es
      exact ⟨.cons c cs, .cons hc hd⟩

end

end Hstar
