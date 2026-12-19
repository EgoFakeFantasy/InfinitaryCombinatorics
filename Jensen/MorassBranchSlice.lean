import MorassInsideCarrier

/-! # The initial-segment law for comparisons

Intersecting with the carrier of an earlier visible limit retains
all tests even further down, with exactly the same seed.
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

theoremₛ LayerBounds_d.localize (h : LayerBounds_d (pairs Z) ω κ α X)
    (same : ∀ z, M.mem z α → (M.mem z X ↔ M.mem z Y)) :
    LayerBounds_d (pairs Z) ω κ α Y := by
  constructor
  · intro b ba by' up
    obtain ⟨η,ha,hx,g⟩ := h.1 _ ba ((same _ ba).mpr by') up
    exact ⟨η,ha,(same _ ha).mp hx,g⟩
  intro no
  obtain ⟨b,ba,bx,g⟩ := h.2 no
  exact ⟨b,ba,(same _ ba).mp bx,g⟩

theoremₛ layer_inside (v : Layer_d (pairs Z) ω η V N)
    (arc : Archive Z ω T A) (l : Level_d A U L B W E)
    (sub : M.MemberSubset β U) (hb : M.mem η β) : M.mem V U := by
  obtain ⟨_,a⟩ := (arc.read.mp l).2.1
  exact v.mem a arc.hw (((a.stage arc.hw).2.2.2 _).mpr ⟨sub _ hb,v.ord⟩)

theoremₛ slice_mem (cut : Slice_d X U Y) (m : M.mem z U) :
    M.mem z X ↔ M.mem z Y := ⟨fun h => (cut z).mpr ⟨h,m⟩,cut.left z⟩

theoremₛ Branches_d.slice (h : Branches_d (pairs Z) ω A κ β X i)
    (arc : Archive Z ω T A) (l : Level_d A U L B W E)
    (bo : M.IsOrdinal β) (au : M.MemberSubset α U) (ab : M.mem α β) (ax : M.mem α X)
    (sm : SmallLimit_d (pairs Z) ω κ α) (cut : Slice_d X U Y) :
    Branches_d (pairs Z) ω A κ α Y i := by
  have same := fun z (m : M.mem z α) => slice_mem cut (au _ m)
  have tu := (arc.good l).tr
  have sub := bo.transitive _ ab
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro z za zy
    obtain ⟨η,ha,hx,r⟩ := (h.1.2 _ ab ax sm.1).trace.mp sm _ za (cut.left _ zy)
    exact ⟨η,ha,(same _ ha).mp hx,r⟩
  · intro γ ga gy kg
    exact (h.1.2 _ (sub _ ga) (cut.left _ gy) kg).localize
      (fun z zg => same z (sm.2.1.transitive _ ga _ zg))
  · intro η ha hy kh V N D R F v b
    have vu := layer_inside v arc l au ha
    exact (h.2.1 _ (sub _ ha) (cut.left _ hy) kh _ _ _ _ _ v b).localize arc b
      (fun _ zv => slice_mem cut (tu _ vu _ zv)) (slice_mem cut vu).mp
  intro γ ga gy s
  obtain ⟨V,N,D,R,F,t,p,Q,v,d,vx,q,c⟩ := h.2.2 _ (sub _ ga) (cut.left _ gy) s
  obtain ⟨η,ha,b⟩ := v.below arc sm l au s.1 ga
  have vu := layer_inside b arc l au ha
  have eq : Slice_d Y V Q := fun z => (q z).trans
    ⟨fun w => ⟨(slice_mem cut (tu _ vu _ w.2)).mp w.1,w.2⟩,fun w => ⟨cut.left _ w.1,w.2⟩⟩
  exact ⟨_,_,_,_,_,_,_,_,v,d,(slice_mem cut vu).mp vx,eq,c⟩

end InfinitaryCombinatorics.Jensen.Morass
