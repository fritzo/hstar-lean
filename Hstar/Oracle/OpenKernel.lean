module

public import Hstar.Oracle.CutCalculus

/-! # A finite equational interface to substitution on open expressions -/

@[expose] public section
namespace Hstar.Observation.Completion.Cut

/-- The fields are untyped operations. The equations also hold on malformed inputs. -/
structure Frame (U : Type) where
  pair : U → U → U
  hd : U → U
  tl : U → U
  dot : U → U → U
  ident : U
  first : U
  rest : U
  push : U → U → U
  lit : Atom → U
  node : U → U → U
  wrap : U → U
  hd_pair : ∀ a b, hd (pair a b) = a
  tl_pair : ∀ a b, tl (pair a b) = b
  assoc : ∀ a b c, dot (dot a b) c = dot a (dot b c)
  right : ∀ a, dot a ident = a
  first_push : ∀ a b, dot first (push a b) = a
  rest_push : ∀ a b, dot rest (push a b) = b
  lit_dot : ∀ a b, dot (lit a) b = lit a
  node_dot : ∀ a b c, dot (node a b) c = node (dot a c) (dot b c)
  wrap_dot : ∀ a b, dot (wrap a) b = wrap (dot a (push first (dot b rest)))

namespace Frame
open Raw
variable {U : Type} (m : Frame U)

def proj : ℕ → U
  | 0 => m.first
  | n+1 => m.dot (proj n) m.rest

def enc : Raw → U
  | .var n => m.proj n
  | .lit a => m.lit a
  | .ap a b => m.node (enc a) (enc b)
  | .bind p => m.wrap (enc p)

def liftEnv (s : U) := m.push m.first (m.dot s m.rest)
def shift (p : U) := m.dot p m.rest
def insert (p : U) := m.dot p (m.liftEnv m.rest)
def inst (p a : U) := m.dot p (m.push a m.ident)

theorem reindex (p : Raw) (r : ℕ → ℕ) (s : U)
    (h : ∀ i, m.proj (r i) = m.dot (m.proj i) s) :
    m.enc (p.ren r) = m.dot (m.enc p) s := by
  induction p generalizing r s with
  | var i => exact h i
  | lit a => exact (m.lit_dot _ _).symm
  | ap a b i j => rw [ren, enc, enc, m.node_dot, i r s h, j r s h]
  | bind p i =>
    rw [ren, enc, enc, m.wrap_dot]
    congr 1
    apply i
    rintro (_ | k)
    · exact (m.first_push _ _).symm
    rw [up, proj, proj, m.assoc, m.rest_push, h, m.assoc]

theorem enc_shift (p : Raw) : m.enc p.shift = m.shift (m.enc p) :=
  m.reindex p Nat.succ _ fun _ => rfl

theorem enc_ins (p : Raw) : m.enc (ins p) = m.insert (m.enc p) := by
  apply m.reindex
  rintro (_ | k)
  · exact (m.first_push _ _).symm
  rw [up, proj, proj, liftEnv, m.assoc, m.assoc, m.rest_push]

theorem substitution (p : Raw) (σ : ℕ → Raw) (s : U)
    (h : ∀ i, m.enc (σ i) = m.dot (m.proj i) s) :
    m.enc (p.sub σ) = m.dot (m.enc p) s := by
  induction p generalizing σ s with
  | var i => exact h i
  | lit a => exact (m.lit_dot _ _).symm
  | ap a b i j => rw [sub, enc, enc, m.node_dot, i σ s h, j σ s h]
  | bind p i =>
    rw [sub, enc, enc, m.wrap_dot]
    congr 1
    apply i
    rintro (_ | k)
    · exact (m.first_push _ _).symm
    rw [liftSub, m.enc_shift, shift, h, proj, m.assoc, m.assoc, m.rest_push]

theorem enc_inst (p a : Raw) : m.enc (p.inst a) = m.inst (m.enc p) (m.enc a) := by
  apply m.substitution
  rintro (_ | k)
  · exact (m.first_push _ _).symm
  rw [plug, enc, proj, m.assoc, m.rest_push, m.right]

end Frame
end Hstar.Observation.Completion.Cut
