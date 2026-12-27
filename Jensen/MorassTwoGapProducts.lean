import MorassTwoGapEntrance

/-! # Composition and the fixed-entrance rule

On strict levels gap reflection passes through both factors of a
vertical product. An upper successor needs just one right branch
with the fixed-entrance property, up to equality of the actions.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


set_predicate GoodEntrance_d / morassTwoGoodEntrance_m (D U i k a b) in M :=
  ⟪∃ m c, Leg_d(U,i,k,m) ∧ Right_d(D,a,b,c,m) ∧ FixedEntrance_d(D,c,m)⟫

set_predicate GoodEntrances_d / morassTwoGoodEntrances_m (D U H) in M :=
  ⟪∀ k ∈ H, ∀ i ∈ k, Formula.satisfies_isSuccessor_iff(k,i) →
    ∀ a A b B, Cell_d(U,i,a,A) → Cell_d(U,k,b,B) → GoodEntrance_d(D,U,i,k,a,b)⟫

set_predicate ReflectiveAt_d / morassTwoReflectiveAt_m (D U k) in M :=
  ⟪∀ i ∈ k, ∀ a A f, Cell_d(U,i,a,A) → Leg_d(U,i,k,f) → Reflective_d(D,a,f)⟫

namespace Through
variable (through : Through D a b c m l r)
include through

theoremₛ split_leg (q : SquareLeg_d D a m i j u v f g) :
    ∃ x y h, SquareLeg_d D a l i j x y f h ∧ SquareLeg_d D b r x y u v h g := by
  have ia : Le_d i a := .inr (q.1.below through.ord q.2.1.1)
  obtain ⟨x,xb,ix,xu⟩ := through.eq.level through.first through.last through.full ia q.2.2.1
  obtain ⟨y,yb,jy,yv⟩ := through.eq.level through.first through.last through.full q.1 q.2.2.2.1
  obtain ⟨h,p,t,z⟩ := through.eq.image through.first through.last through.full
    q.1 xb yb ix jy q.2.1 q.2.2.2.2 through.ord
  exact ⟨x,y,h,⟨q.1,q.2.1,ix,jy,t⟩,yb,p,xu,yv,z⟩

theoremₛ reflective (p : Reflective_d D a l) (q : Reflective_d D b r) :
    Reflective_d D a m := by
  intro j ja i u v f g t h gap
  obtain ⟨x,y,e,one,two⟩ := through.split_leg h
  obtain ⟨s,_,st,h'⟩ := q _ (through.first.lt ja one.2.2.2.1) _ _ _ _ _ _ two gap
  obtain ⟨z,lab,zs,early⟩ := p _ ja _ _ _ _ _ _ one h'
  exact ⟨z,lab,through.eq.2.1 _ _ _ _ _ (.inr (h.1.below through.ord h.2.1.1)) lab
    one.2.2.1 zs st,early⟩

end Through

theoremₛ Reflective_d.congr (h : Reflective_d D a f) (oa : M.IsOrdinal a)
    (ef : Embedding_d D a b f) (eg : Embedding_d D a b g)
    (e : Equal_d D a g f) : Reflective_d D a g := by
  intro j ja i u v p q t s gap
  have ia : Le_d i a := .inr (oa.transitive _ ja _ s.2.1.1)
  obtain ⟨_,l,m,b'⟩ := h _ ja _ _ _ _ _ _
    ⟨s.1,s.2.1,e.1 _ _ ia s.2.2.1,e.1 _ _ s.1 s.2.2.2.1,
      e.2.2 _ _ _ _ s.1 s.2.1 s.2.2.2.2⟩ gap
  exact ⟨_,l,(e.symm eg ef oa).2.1 _ _ _ ia l m,b'⟩

theoremₛ GoodEntrance_d.reflective (good : GoodEntrance_d D U i k a b)
    (st : Stage Z D N) (lim : M.IsLimitOrdinal N) (an' : M.mem a N) (bn : M.mem b N)
    (row : Transition_d D U k b) (s : M.SuccessorOf k i) (ci : Cell_d U i a A)
    (p : Leg_d U i k f) : Reflective_d D a f := by
  obtain ⟨_,_,leg,right,fixed⟩ := good
  have oa := st.ord.mem an'
  have em := row.map ci leg
  have ctx : GapFrame Z D N a b f := ⟨st,lim,an',bn,row.map ci p⟩
  obtain ⟨_,_,_,r,_,cases⟩ := row.step s ci
  rcases cases _ leg with eq|⟨_,l⟩
  · rcases cases _ p with e|⟨_,l⟩
    · have step : GapFrame Z D N a b _ := ⟨st,lim,an',bn,em⟩
      exact (step.right right fixed).congr oa em ctx.em
        (e.trans (eq.symm em (row.map ci r) oa))
    intro j ja i' u v g h t q gap
    exact ctx.below_fixed q l.2.1 oa ja gap
  exact (right.not_left em Z l).elim

end InfinitaryCombinatorics.Jensen.MorassTwo
