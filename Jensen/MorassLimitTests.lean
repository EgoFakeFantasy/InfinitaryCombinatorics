import MorassApproximation

/-! # Passing the collapse and bound tests at a limit

Use one collapse of the fixed full hull for every finite request.
To check a point of the limiting small hull choose a later seed
than a first occurrence of the point. In reverse, request its image.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

theoremₛ VisibleReduction_d.at_limit (src : Basis Z ω U B W r)
    (il : M.IsLimitOrdinal i) (g : Hull_d U B r i q q J)
    (req : Approximates Z ω i X fun j Y =>
      ∃ I, Hull_d U B r j q q I ∧ VisibleReduction_d Y H I) :
    VisibleReduction_d X H J := by
  obtain ⟨Y,sub,_,_,_,_,V,vy,f,tv,iso,_⟩ := req.one src.hw il
  refine (visible_reduction_iff Z iso tv).mpr ⟨sub _ vy,?_⟩
  intro x y e
  constructor
  · intro m
    obtain ⟨a,ai,_,k,n⟩ := src.initial_point il g m
    obtain ⟨P,s,j,ji,aj,_,u,v⟩ := (req a ai).take src.hw
    have sub' := (il.1.mem ji).transitive _ aj
    exact s _ ((((visible_reduction_iff Z iso tv).mp v).2 _ _ e).mp (k.seed_mono u sub' _ n))
  intro m
  obtain ⟨_,_,j,ji,n,_,u,v⟩ := (req.mark src.hw m).one src.hw il
  exact u.seed_mono g (il.1.transitive _ ji) _
    ((((visible_reduction_iff Z iso tv).mp v).2 _ _ e).mpr n)

theoremₛ ExactCaps_d.at_limit (hw : M.IsOmega ω)
    (il : M.IsLimitOrdinal i) (g : Hull_d U B r i q q J)
    (req : Approximates Z ω i X fun j Y =>
      ∃ I, Hull_d U B r j q q I ∧ ExactCaps_d β Y H I) :
    ExactCaps_d β X H J := by
  intro b m bx h
  obtain ⟨_,_,_,ji,n,_,k,v⟩ := (req.mark hw bx).one hw il
  exact v _ m n fun z zb zi => h _ zb (k.seed_mono g (il.1.transitive _ ji) _ zi)

theoremₛ CutReflection_d.at_limit (src : Basis Z ω U B W s)
    (il : M.IsLimitOrdinal i) (req : Approximates Z ω i X fun j Y =>
      CutReflection_d (pairs Z) ω h β U B W s Y j) :
    CutReflection_d (pairs Z) ω h β U B W s X i := by
  intro r q sample H J f g
  have cut := src.cut (sample.1.earlier src.ord).1.1
  have test : Approximates Z ω i X fun j Y =>
      ∃ I, Hull_d U B r j q q I ∧ CutResponse_d β Y H I := by
    intro a ai
    apply (req.sample src sample a ai).imply
    rintro Y ⟨sub,j,ji,aj,t,h⟩
    obtain ⟨I,k⟩ := cut.hull (sub_comp (il.1.transitive _ ji) (sub_comp g.2.1.1 g.1))
      t.2.2.1 t.2.2.1
    exact ⟨sub,j,ji,aj,I,k,h _ _ t _ _ f k⟩
  refine ⟨?_,ExactCaps_d.at_limit (Z := Z) src.hw il g ?_,VisibleReduction_d.at_limit cut il g ?_⟩
  · obtain ⟨_,sub,_,_,_,_,⟨b,m,n,u⟩,_⟩ := test.one src.hw il
    exact ⟨b,m,sub _ n,u⟩
  · exact test.imply fun _ _ ⟨I,k,v⟩ => ⟨I,k,v.2.1⟩
  exact test.imply fun _ _ ⟨I,k,v⟩ => ⟨I,k,v.2.2⟩

end InfinitaryCombinatorics.Jensen.Morass
