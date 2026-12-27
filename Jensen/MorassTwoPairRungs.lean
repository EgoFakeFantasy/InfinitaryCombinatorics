import MorassTwoRungAtLimit

/-! # All horizontal maps at every internal limit of a paired run

The earlier stage times are strictly increasing. Continuity at a
limit site gives a genuine limit of physical times. The two columns
therefore supply a cofinal sequence to which the horizontal history
theorem applies, even after copying the run into larger tables.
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

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

set_predicate PairRungs_d / morassTwoPairRungs_m (B C P F V) in M :=
  ⟪(∀ l D U i x f z p h E T j y g w q s t, PairAt_d(P,l,D,U,i,x,f,z,p) →
      PairAt_d(P,h,E,T,j,y,g,w,q) → Map_d(B,l,h,s) → Map_d(C,l,h,t) →
      MarkedSquare_d(F,V,i,j,x,y,z,w,f,g,p,q,s,t)) ∧
    ∀ h E T j y g w q, PairAt_d(P,h,E,T,j,y,g,w,q) →
      Formula.satisfies_isLimitOrdinal_iff(h) → ∃ R, RungBook_d(F,V,P,h,j,y,w,R)⟫

theoremₛ PairRun.rungs (run : PairRun Z κ B C P Γ)
    (one : OrdinalPlan_d κ Γ B) (two : OrdinalPlan_d κ Γ C)
    (ctx : UpperDiagram Z F N V H) (rec₀ : PairRecord_d B C P F V)
    (times : ∀ l D U i x f z p, PairAt_d P l D U i x f z p → M.mem i H) :
    PairRungs_d B C P F V := by
  constructor
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b c d
    exact ((rec₀.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b).2 _ _ c d).square ctx
      (times _ _ _ _ _ _ _ _ b)
  intro h E T j y g w q site lim
  have jh := times _ _ _ _ _ _ _ _ site
  have hg := site.index run.seq
  have cof := (run.state site).2.2 lim
  have lim' : M.IsLimitOrdinal j := by
    obtain ⟨_,lh⟩ := lim.2.1
    obtain ⟨_,_,_,_,_,_,_,u,_⟩ := run.atPair _ (one.1.transitive _ hg _ lh)
    refine ⟨ctx.ord.mem jh,⟨_,(run.link u site lh).1⟩,?_⟩
    intro k kj
    obtain ⟨_,lh,_,_,_,_,_,_,_,v,e⟩ := cof _ kj
    exact ⟨_,(run.link v site lh).1,e⟩
  have atTop : RungCone Z κ B C P Γ F N V H h j y w := by
    refine ⟨run,ctx,lim.1,one.1.transitive _ hg,jh,lim',
      (rec₀.1 _ _ _ _ _ _ _ _ site).2.2.1,cof,?_⟩
    intro l D U i x f z p lh v
    obtain ⟨_,s⟩ := one.leg hg lh
    obtain ⟨_,t⟩ := two.leg hg lh
    exact ((rec₀.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v site).2 _ _ s t).link.rail
  exact atTop.book (run.state site).1.2.1

end InfinitaryCombinatorics.Jensen.MorassTwo
