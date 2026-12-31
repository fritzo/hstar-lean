module

/-! # A small dependent calculus with explicit substitutions

The syntax is independent of the program model. Contexts list newest variables first.
A judgment of term equality includes typing. Types need not have codes.
Only the separate collection of observable types is named by the universe.
-/

@[expose] public section
namespace Hstar.DependentSyntax

/-- The same expression language describes terms and maps between contexts.
The judgments distinguish the two uses. -/
inductive Expr
  | newest
  | drop
  | ident
  | sub (t v : Expr)
  | lam (t : Expr)
  | app (t v : Expr)
  | pair (t v : Expr)
  | fst (t : Expr)
  | snd (t : Expr)
  | universeCode
  | star

def Expr.graph (t : Expr) := pair t ident
def Expr.lift (v : Expr) := pair newest (v.sub drop)
def Expr.call (t : Expr) := app (t.sub drop) newest

mutual
inductive SortExpr
  | unit
  | el (t : Expr)
  | pi (a c : SortExpr)
  | sigma (a c : SortExpr)
  | sub (a : SortExpr) (t : Expr)
  | prf (p : Proposition)
inductive Proposition
  | equal (a : SortExpr) (t u : Expr)
  | all (a : SortExpr) (p : Proposition)
  | sub (p : Proposition) (t : Expr)
end

def SortExpr.arr (a c : SortExpr) := pi a (c.sub .drop)

def codes := SortExpr.el .universeCode
def SortExpr.inst (a : SortExpr) (t : Expr) := a.sub t.graph

abbrev Telescope := List SortExpr

inductive Judgment
  | context (g : Telescope)
  | forms (g : Telescope) (a : SortExpr)
  | states (g : Telescope) (p : Proposition)
  | maps (g h : Telescope) (t : Expr)
  | conv (g : Telescope) (a c : SortExpr)
  | eq (g : Telescope) (a : SortExpr) (t u : Expr)
  | proves (g : Telescope) (p : Proposition)

def typed (g : Telescope) (a : SortExpr) (t : Expr) := Judgment.eq g a t t

inductive Derives : Judgment → Prop
  | empty : Derives (.context [])
  | extend {g : Telescope} {a : SortExpr} : Derives (.forms g a) → Derives (.context (a :: g))
  | unit {g : Telescope} : Derives (.context g) → Derives (.forms g .unit)
  | codes {g : Telescope} : Derives (.context g) → Derives (.forms g codes)
  | el {g : Telescope} {t : Expr} :
      Derives (.context g) → Derives (typed g codes t) → Derives (.forms g (.el t))
  | pi {g : Telescope} {a c : SortExpr} :
      Derives (.forms g a) → Derives (.forms (a :: g) c) → Derives (.forms g (.pi a c))
  | sigma {g : Telescope} {a c : SortExpr} :
      Derives (.forms g a) → Derives (.forms (a :: g) c) → Derives (.forms g (.sigma a c))
  | reindex {g h : Telescope} {a : SortExpr} {t : Expr} :
      Derives (.forms h a) → Derives (.context g) → Derives (.maps g h t) →
      Derives (.forms g (.sub a t))
  | identity {g : Telescope} {a : SortExpr} {t u : Expr} :
      Derives (.forms g a) → Derives (typed g a t) → Derives (typed g a u) →
      Derives (.states g (.equal a t u))
  | all {g : Telescope} {a : SortExpr} {p : Proposition} :
      Derives (.forms g a) → Derives (.states (a :: g) p) → Derives (.states g (.all a p))
  | pull {g h : Telescope} {t : Expr} {p : Proposition} :
      Derives (.states h p) → Derives (.maps g h t) → Derives (.states g (.sub p t))
  | proofs {g : Telescope} {p : Proposition} :
      Derives (.context g) → Derives (.states g p) → Derives (.forms g (.prf p))
  | ident {g : Telescope} : Derives (.context g) → Derives (.maps g g .ident)
  | drop {g : Telescope} {a : SortExpr} : Derives (.forms g a) → Derives (.maps (a :: g) g .drop)
  | graph {g : Telescope} {a : SortExpr} {t : Expr} :
      Derives (.forms g a) → Derives (typed g a t) → Derives (.maps g (a :: g) t.graph)
  | comp {g h l : Telescope} {t v : Expr} :
      Derives (.maps g h t) → Derives (.maps h l v) → Derives (.maps g l (.sub v t))
  | lift {g h : Telescope} {a : SortExpr} {t : Expr} :
      Derives (.forms h a) → Derives (.maps g h t) →
      Derives (.maps (a.sub t :: g) (a :: h) t.lift)
  | refl {g : Telescope} {a : SortExpr} : Derives (.forms g a) → Derives (.conv g a a)
  | flip {g : Telescope} {a c : SortExpr} : Derives (.conv g a c) → Derives (.conv g c a)
  | chain {g : Telescope} {a c d : SortExpr} :
      Derives (.conv g a c) → Derives (.conv g c d) → Derives (.conv g a d)
  | codeEq {g : Telescope} {t u : Expr} :
      Derives (.eq g codes t u) → Derives (.conv g (.el t) (.el u))
  | subCodes {g h : Telescope} {t : Expr} :
      Derives (.maps g h t) → Derives (.conv g (codes.sub t) codes)
  | subEl {g h : Telescope} {t v : Expr} : Derives (typed h codes v) → Derives (.maps g h t) →
      Derives (.conv g ((SortExpr.el v).sub t) (.el (v.sub t)))
  | subPi {g h : Telescope} {a c : SortExpr} {t : Expr} :
      Derives (.forms h (.pi a c)) → Derives (.maps g h t) →
      Derives (.conv g ((SortExpr.pi a c).sub t) (.pi (a.sub t) (c.sub t.lift)))
  | subSigma {g h : Telescope} {a c : SortExpr} {t : Expr} :
      Derives (.forms h (.sigma a c)) → Derives (.maps g h t) →
      Derives (.conv g ((SortExpr.sigma a c).sub t) (.sigma (a.sub t) (c.sub t.lift)))
  | subArr {g h : Telescope} {a c : SortExpr} {t : Expr} :
      Derives (.forms h a) → Derives (.forms h c) → Derives (.maps g h t) →
      Derives (.conv g ((a.arr c).sub t) ((a.sub t).arr (c.sub t)))
  | arrConv {g : Telescope} {a c d : SortExpr} :
      Derives (.forms g a) → Derives (.conv g c d) → Derives (.conv g (a.arr c) (a.arr d))
  | cancel {g : Telescope} {a c : SortExpr} {t : Expr} :
      Derives (.forms g c) → Derives (typed g a t) → Derives (.conv g ((c.sub .drop).inst t) c)
  | convert {g : Telescope} {a c : SortExpr} {t u : Expr} :
      Derives (.context g) → Derives (.eq g a t u) → Derives (.conv g a c) → Derives (.eq g c t u)
  | symm {g : Telescope} {a : SortExpr} {t u : Expr} :
      Derives (.forms g a) → Derives (.eq g a t u) → Derives (.eq g a u t)
  | trans {g : Telescope} {a : SortExpr} {t u v : Expr} :
      Derives (.forms g a) → Derives (.eq g a t u) → Derives (.eq g a u v) →
      Derives (.eq g a t v)
  | use {g : Telescope} {a : SortExpr} :
      Derives (.forms g a) → Derives (typed (a :: g) (a.sub .drop) .newest)
  | select {g : Telescope} {a : SortExpr} {t : Expr} :
      Derives (typed g a t) → Derives (.eq g a (.sub .newest t.graph) t)
  | selfCode {g : Telescope} : Derives (.context g) → Derives (typed g codes .universeCode)
  | star {g : Telescope} : Derives (.context g) → Derives (typed g .unit .star)
  | subst {g h : Telescope} {a : SortExpr} {t u v : Expr} :
      Derives (.eq h a t u) → Derives (.maps g h v) →
      Derives (.eq g (a.sub v) (t.sub v) (u.sub v))
  | lam {g : Telescope} {a c : SortExpr} {t u : Expr} :
      Derives (.forms g a) → Derives (.eq (a :: g) c t u) →
      Derives (.eq g (.pi a c) (.lam t) (.lam u))
  | app {g : Telescope} {a c : SortExpr} {t u v w : Expr} :
      Derives (.eq g (.pi a c) t u) → Derives (.eq g a v w) →
      Derives (.eq g (c.inst v) (.app t v) (.app u w))
  | eta {g : Telescope} {a c : SortExpr} {t : Expr} :
      Derives (typed g (.pi a c) t) → Derives (.eq g (.pi a c) t (.lam t.call))
  | beta {g : Telescope} {a c : SortExpr} {t u : Expr} :
      Derives (typed (a :: g) c t) → Derives (typed g a u) →
      Derives (.eq g (c.inst u) (.app (.lam t) u) (t.sub u.graph))
  | funext {g : Telescope} {a c : SortExpr} {t u : Expr} :
      Derives (.forms (a :: g) c) → Derives (.eq (a :: g) c t.call u.call) →
      Derives (.eq g (.pi a c) t u)
  | pair {g : Telescope} {a c : SortExpr} {t u v w : Expr} :
      Derives (.forms (a :: g) c) → Derives (.eq g a t u) → Derives (.eq g (c.inst t) v w) →
      Derives (.eq g (.sigma a c) (.pair t v) (.pair u w))
  | fst {g : Telescope} {a c : SortExpr} {t u : Expr} :
      Derives (.eq g (.sigma a c) t u) → Derives (.eq g a (.fst t) (.fst u))
  | snd {g : Telescope} {a c : SortExpr} {t u : Expr} : Derives (.eq g (.sigma a c) t u) →
      Derives (.eq g (c.inst (.fst t)) (.snd t) (.snd u))
  | firstPair {g : Telescope} {a c : SortExpr} {t v : Expr} :
      Derives (.forms (a :: g) c) → Derives (typed g a t) → Derives (typed g (c.inst t) v) →
      Derives (.eq g a (.fst (.pair t v)) t)
  | secondPair {g : Telescope} {a c : SortExpr} {t v : Expr} :
      Derives (.forms (a :: g) c) → Derives (typed g a t) → Derives (typed g (c.inst t) v) →
      Derives (.eq g (c.inst t) (.snd (.pair t v)) v)
  | pairEta {g : Telescope} {a c : SortExpr} {t : Expr} : Derives (typed g (.sigma a c) t) →
      Derives (.eq g (.sigma a c) t (.pair (.fst t) (.snd t)))
  | transport {g : Telescope} {a c : SortExpr} {t u v w : Expr} :
      Derives (.forms (a :: g) c) → Derives (.eq g a t u) →
      Derives (.eq g (c.inst t) v w) → Derives (.eq g (c.inst u) v w)
  | witness {g : Telescope} {p : Proposition} :
      Derives (.context g) → Derives (.states g p) → Derives (.proves g p) →
      Derives (typed g (.prf p) .star)
  | irrelevant {g : Telescope} {t u : Expr} {p : Proposition} :
      Derives (.context g) → Derives (typed g (.prf p) t) →
      Derives (typed g (.prf p) u) → Derives (.eq g (.prf p) t u)
  | read {g : Telescope} {t : Expr} {p : Proposition} :
      Derives (.context g) → Derives (typed g (.prf p) t) → Derives (.proves g p)
  | introEq {g : Telescope} {a : SortExpr} {t u : Expr} :
      Derives (.forms g a) → Derives (typed g a u) → Derives (.eq g a t u) →
      Derives (.proves g (.equal a t u))
  | reflectEq {g : Telescope} {a : SortExpr} {t u : Expr} :
      Derives (.forms g a) → Derives (typed g a u) → Derives (.proves g (.equal a t u)) →
      Derives (.eq g a t u)
  | generalize {g : Telescope} {a : SortExpr} {p : Proposition} :
      Derives (.states (a :: g) p) → Derives (.proves (a :: g) p) →
      Derives (.proves g (.all a p))
  | specialize {g : Telescope} {a : SortExpr} {t : Expr} {p : Proposition} :
      Derives (.states (a :: g) p) → Derives (.proves g (.all a p)) →
      Derives (typed g a t) → Derives (.proves g (.sub p t.graph))

end Hstar.DependentSyntax
