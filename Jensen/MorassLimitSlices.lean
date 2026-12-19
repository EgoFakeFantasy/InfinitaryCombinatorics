import MorassLimitTests

/-! # Limits of the lower tests and of a single comparison

The limiting slice is determined by the small hulls themselves.
Every element of the slice occurs in an approximation and every
element of the generated hull occurs before the limit.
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

theoremₛ LowerTests_d.at_limit (src : Basis Z ω U B W s)
    (il : M.IsLimitOrdinal i) (req : Approximates Z ω i X fun j Y =>
      LowerTests_d (pairs Z) ω h U B W s Y j) :
    LowerTests_d (pairs Z) ω h U B W s X i := by
  constructor
  · intro r seg q fq qu qx H J f g z zh zx
    obtain ⟨_,_,j,ji,zy,qy,v⟩ := ((req.finite src.hw fq qx).mark src.hw zx).one src.hw il
    have sub := il.1.transitive _ ji
    obtain ⟨_,k⟩ := (src.cut seg.1).hull (sub_comp sub (sub_comp g.2.1.1 g.1)) qu qu
    exact k.seed_mono g sub _ (v.1 _ seg _ fq qu qy _ _ f k z zh zy)
  intro r q sample H J f g
  have cut := src.cut (sample.1.earlier src.ord).1.1
  have test : Approximates Z ω i X fun j Y =>
      ∃ I, Hull_d U B r j q q I ∧ InsideResponse_d U Y H I := by
    intro a ai
    apply (req.sample src sample a ai).imply
    rintro Y ⟨sub,j,ji,aj,t,h⟩
    obtain ⟨I,k⟩ := cut.hull (sub_comp (il.1.transitive _ ji) (sub_comp g.2.1.1 g.1))
      t.2.2.1 t.2.2.1
    exact ⟨sub,j,ji,aj,I,k,h.2 _ _ t _ _ f k⟩
  refine ⟨VisibleReduction_d.at_limit cut il g ?_,?_⟩
  · exact test.imply fun _ _ ⟨I,k,v⟩ => ⟨I,k,v.1⟩
  intro b bu bx
  exact ExactCaps_d.at_limit src.hw il g
    ((test.mark src.hw bx).imply fun _ _ ⟨m,I,k,v⟩ => ⟨I,k,v.2 _ bu m⟩)

theoremₛ Hull_d.at_limit (src : Basis Z ω U B W s) (il : M.IsLimitOrdinal i)
    (iu : M.MemberSubset i U) (pu : M.MemberSubset p U)
    (req : Approximates Z ω i X fun j Y => Hull_d U B s j p p Y) :
    Hull_d U B s i p p X := by
  obtain ⟨V,g⟩ := src.hull iu pu pu
  have xv : M.MemberSubset X V := by
    intro z zx
    obtain ⟨_,_,_,ji,m,k⟩ := (req.mark src.hw zx).one src.hw il
    exact k.seed_mono g (il.1.transitive _ ji) _ m
  have vx : M.MemberSubset V X := by
    intro z zv
    obtain ⟨a,ai,_,k,m⟩ := src.initial_point il g zv
    obtain ⟨_,sub,j,ji,aj,v⟩ := (req a ai).take src.hw
    exact sub _ (k.seed_mono v ((il.1.mem ji).transitive _ aj) _ m)
  exact sub_eq Z vx xv ▸ g

theoremₛ SpanComparison_d.at_limit (src : Basis Z ω U B W s)
    (il : M.IsLimitOrdinal i) (iu : M.MemberSubset i U) (pu : M.MemberSubset p U)
    (req : Approximates Z ω i X fun j Y =>
      SpanComparison_d (pairs Z) ω h β U B W s p j Y) :
    SpanComparison_d (pairs Z) ω h β U B W s p i X := by
  have hull := Hull_d.at_limit src il iu pu (req.imply fun _ _ v => v.1)
  obtain ⟨_,sub,_,_,_,hy,_,⟨e,es,on⟩,_⟩ := req.one src.hw il
  refine ⟨hull,sub _ hy,hull.fix_iff.mpr ?_,⟨e,es,on.mono sub⟩,
    CutReflection_d.at_limit src il (req.imply fun _ _ v => v.2.2.2.2)⟩
  intro z zh zx
  obtain ⟨_,_,_,ji,m,v⟩ := (req.mark src.hw zx).one src.hw il
  exact il.1.transitive _ ji _ (v.1.fix_iff.mp v.2.2.1 _ zh m)

end InfinitaryCombinatorics.Jensen.Morass
