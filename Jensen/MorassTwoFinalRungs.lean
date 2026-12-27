import MorassTwoPairRungs

/-! # The complete horizontal fibre between the two terminal coordinates

Use the actual table at κ. Earlier limit fibres and the fibre from κ
to ξ are all computed in this one diagram. The comparison on each
horizontal map uses the same two point graphs as the ordinal marks.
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

set_predicate FinalRungs_d / morassTwoFinalRungs_m (κ B C P F V ξ g q R) in M :=
  ⟪PairRungs_d(B,C,P,F,V) ∧ RungBook_d(F,V,P,κ,κ,κ,ξ,R) ∧
    ∀ l D U i x f z p s t, PairAt_d(P,l,D,U,i,x,f,z,p) →
      Map_d(B,l,κ,s) → Map_d(C,l,κ,t) → MarkedSquare_d(F,V,i,κ,x,κ,z,ξ,f,g,p,q,s,t)⟫

theoremₛ PairCap_d.rungs (cap : PairCap_d (pairs Z) κ θ B C P E T F V ξ g q)
    (ot : M.IsOrdinal θ) (lim : M.IsLimitOrdinal κ)
    (one : TerminalPlan_d κ θ δ Γ B) (two : TerminalPlan_d κ θ γ Λ C)
    (run : PairRun Z κ B C P κ) : ∃ R, FinalRungs_d κ B C P F V ξ g q R := by
  obtain ⟨N,H,_,top,_⟩ := cap.2.2.2.1.1.1
  have up := top.upper ot
  have kh := top.2.2.2.2.2.1.predecessor_mem
  have old := run.rungs one.2.1 two.2.1 up cap.2.2.1 (fun _ _ _ _ _ _ _ _ v =>
    up.ord.transitive _ kh _ ((run.state v).1.1.1.small lim.1))
  have cone : RungCone Z κ B C P κ F N V H κ κ κ ξ := by
    refine ⟨run,up,lim.1,fun _ h => h,kh,lim,cap.2.2.2.1.2.2.1,cap.2.2.2.2.2 lim,?_⟩
    intro l D U i x f z p lk site
    obtain ⟨_,s⟩ := one.2.2.1.leg one.1.predecessor_mem lk
    obtain ⟨_,t⟩ := two.2.2.1.leg two.1.predecessor_mem lk
    exact (cap.arc site s t).link.rail
  obtain ⟨R,book⟩ := cone.book cap.2.2.2.1.2.1
  exact ⟨R,old,book,fun _ _ _ _ _ _ _ _ _ _ site s t => (cap.arc site s t).square up kh⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
