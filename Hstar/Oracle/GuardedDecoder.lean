module

public import Hstar.Oracle.QueryCalculus
public import Hstar.Oracle.SequentEquality
public import Hstar.Oracle.SequentLogic

/-! # Local cancellation and fold equations from a single guarded comparison
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Sequent.Guarded
open Shallow
variable {U : Type} [Frame U]
local notation "B" => basis U
local notation "hd" => (Basis.hd B)
local notation "tl" => (Basis.tl B)
local notation "I" => (Basis.i B)
local notation "K" => (Basis.k B)
local notation "BOT" => Basis.ap B K (Basis.bot B)
local notation "TOP" => Basis.ap B K (Basis.top B)
local notation "comp" => (Basis.dot B)
local notation "sub" => (Basis.sub B)
local notation "fail" => absurdQ U
local notation "Q" => Cell U

/-- At environment e the callback maps an input y to a (u (x e) y) (x e).
The recursive call is the original program u, even outside the data. -/
def callback (u a x : U) :=
  (B).dot ((B).ap (B).unc ((B).bin a ((B).bin u tl hd) tl)) x

/-- Only the seed has a global decoding equation. The other conversions
are independent of which programs are data. -/
structure Machine (U : Type) [Frame U] where
  decoder : U
  right : U
  fold : U
  iter : Iterates (basis U) fold
  seed : (basis U).dot decoder (basis U).zeroT = (basis U).ap (basis U).k (basis U).k
  applyConst : ∀ f x, let b := basis U
                      b.sub (b.ap b.k f) x = b.dot f x
  branch : ∀ x u v, let b := basis U
                    b.sub (b.sub (b.dot right x) u) v = b.sub v x
  unfoldFold : ∀ f a x y, let b := basis U
                          let u := b.foldWith fold f a
                          b.bin u x y = b.sub (b.sub (b.dot decoder y) (b.dot f x))
                            (callback u a x)

variable {r : Cell U → Cell U → Prop} {d p : Cell U} {x y : U}

def Reads (r : Q → Q → Prop) (d : Q) (m : Machine U) :=
  r d (Cell.eq (comp m.decoder (B).inr) m.right)

theorem callback_at (u a x y : U) :
    sub (callback u a x) y = (B).bin a ((B).bin u x y) x := by
  have e := congrArg (fun v => comp v ((B).push y x))
    (Frame.beta ((B).bin a ((B).bin u tl hd) tl))
  simp only [(B).distribute,(B).assoc,(B).hd_push,(B).tl_push,(B).bin_dot] at e
  exact e

namespace Machine
variable (m : Machine U)

theorem foldSeed (f a x : U) :
    (B).bin ((B).foldWith m.fold f a) x (B).zeroT = comp f x := by
  rw [m.unfoldFold,m.seed,m.applyConst,Frame.drop]

variable (c : Logic r)
include c

theorem transport (h : r p (Cell.eq x y)) (q : Q) (k : r p (q.pull y)) : r p (q.pull x) := by
  have e := c.substitute x y (q.pull hd)
  simp only [Basis.plug,Cell.pull_pull,(B).hd_push] at e
  exact c.trans (c.pair h k) e

theorem flipEq (h : r p (Cell.eq x y)) : r p (Cell.eq y x) := by
  have e := c.substitute x y (Cell.eq (comp y tl) hd)
  simp only [Basis.plug,Cell.eq_pull,(B).assoc,(B).hd_push,(B).tl_push,(B).right] at e
  exact c.trans (c.pair h (c.identity _ _)) e

theorem chain {z : U} (h : r p (Cell.eq x y)) (k : r p (Cell.eq y z)) :
    r p (Cell.eq x z) := by
  have e := c.substitute x y (Cell.eq hd (comp z tl))
  simp only [Basis.plug,Cell.eq_pull,(B).assoc,(B).hd_push,(B).tl_push,(B).right] at e
  exact c.trans (c.pair h k) e

theorem applyTo (h : r p (Cell.eq x y)) (u : U) : r p (Cell.eq (sub x u) (sub y u)) := by
  have e := c.substitute x y (Cell.eq (sub hd (comp u tl)) (comp (sub y u) tl))
  simp only [Basis.plug,Cell.eq_pull,(B).distribute,(B).assoc,(B).hd_push,
    (B).tl_push,(B).right] at e
  exact c.trans (c.pair h (c.identity _ _)) e

variable {m} (h : Reads r d m)
include h

theorem read (a : r p (d.pull x)) :
    r p (Cell.eq (comp m.decoder ((B).succT x)) (comp m.right x)) := by
  have e := c.pull h x
  rw [Cell.eq_pull,(B).assoc] at e
  exact c.trans a e

theorem foldNext (f a x : U) (b : r p (d.pull y)) :
    let u := (B).foldWith m.fold f a
    r p (Cell.eq ((B).bin u x ((B).succT y)) ((B).bin a ((B).bin u x y) x)) := by
  let u := (B).foldWith m.fold f a
  have e := applyTo c (applyTo c (read c h b) (comp f x)) (callback u a x)
  rw [m.branch,callback_at,← m.unfoldFold] at e
  exact e

theorem apart (a : r p (d.pull x)) :
    r p (arrow (Cell.eq ((B).succT x) (B).zeroT) fail) := by
  apply c.introArrow
  have e := chain c (flipEq c (read c h (c.trans (c.left _ _) a)))
    (c.congruence (c.right _ (Cell.eq ((B).succT x) (B).zeroT)) m.decoder)
  have b := applyTo c (applyTo c e TOP) ((B).ap K BOT)
  rw [m.seed,m.branch,m.applyConst,(B).constant,m.applyConst,Frame.drop] at b
  exact b

theorem cancel (a : r p (d.pull x)) (b : r p (d.pull y)) :
    r p (arrow (Cell.eq ((B).succT x) ((B).succT y)) (Cell.eq x y)) := by
  apply c.introArrow
  have e := c.congruence (c.right p (Cell.eq ((B).succT x) ((B).succT y))) m.decoder
  have g := chain c (chain c (flipEq c (read c h (c.trans (c.left _ _) a))) e)
    (read c h (c.trans (c.left _ _) b))
  have k := applyTo c (applyTo c g BOT) ((B).ap K I)
  rw [m.branch,m.branch,m.applyConst,m.applyConst,(B).left,(B).left] at k
  exact k

end Machine


end Hstar.Observation.Completion.Reflection.Sequent.Guarded
