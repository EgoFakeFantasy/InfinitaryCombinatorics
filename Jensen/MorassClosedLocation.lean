import MorassReflectingHull
import Transitions

/-! # Condensation at a limit of reflecting heights

The image ordinal is the order type of the β-trace, including
when β is the height of the carrier. The standard parameter uses
the whole base κ as its seed before collapse and i afterwards.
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

theoremₛ ordinal_trace (Z : M.Models ZF) (iso : Mc_iso_d X V j)
    (tv : M.TransitiveSet V) (bo : M.IsOrdinal β) :
    ∃ δ, M.IsOrdinal δ ∧ OrdinalTrace_d j V β δ := by
  obtainₛ δ, read := ⟪y ∈ V | ∃ x ∈ β, rd_entry0_sat_l(x,y,j)⟫
  have tr : OrdinalTrace_d j V β δ := by
    refine ⟨fun y m => ((read _).mp m).1,?_⟩
    intro x y e
    constructor
    · exact fun xb => (read _).mpr ⟨(iso.function.bound_l e).2,x,xb,e⟩
    intro m
    obtain ⟨_,a,ab,f⟩ := (read _).mp m
    exact iso.injective _ _ _ f e ▸ ab
  have td : M.TransitiveSet δ := by
    intro y yd b bm
    obtain ⟨x,xb,_,e⟩ := tr.back iso yd
    obtain ⟨a,f⟩ := iso.onto _ (tv _ (tr.1 _ yd) _ bm)
    exact (tr.2 _ _ f).mp (bo.transitive _ xb _ ((iso.member _ _ _ _ f e).mpr bm))
  refine ⟨δ,KP.ordinal_of_transitive_l (ZF.modelsKP Z) td ?_,tr⟩
  intro y yd
  obtain ⟨x,xb,_,e⟩ := tr.back iso yd
  exact Transitions.ordinal_image (ZF.modelsKP Z) iso tv e (bo.mem xb)

theoremₛ ReflectingHull_d.condense (h : ReflectingHull_d (pairs Z) ω U B W s κ β p i X)
    (H : Hierarchy Z ω A) (l : Level_d A U L B W E) (cut : Seg_d W E s)
    (bo : M.IsOrdinal β) (kb : M.mem κ β) (ik : M.mem i κ) (lim : M.IsLimitOrdinal i)
    (std : Standard_d (pairs Z) ω U L B s κ p) :
    ∃ V N D R F t m j δ, Location_d (pairs Z) ω A δ V N D R F t ∧
      Standard_d (pairs Z) ω V N D t i m ∧ OrdinalTrace_d j V β δ ∧ M.mem i δ ∧
      M.IsOrdinal δ ∧ Condensed Z ω U B W s κ p X i V D R t m j ∧
      Reduct X V j L B W s N D R t := by
  obtain ⟨b,kx,fixed,bounds⟩ := h
  obtain ⟨V,N,D,R,F,t,j,g,_,seg,r⟩ :=
    H.collapse l cut b.1 b.2.1.2.2.2.1 b.2.1.2.2.2.2
  obtain ⟨m,cp⟩ := copy_ex Z r.sy.iso b.2.1.2.1
  have dst := H.good g
  have cc : Condensed Z ω U B W s κ p X i V D R t m j :=
    ⟨(H.good l).toBasis.cut cut.1,dst.toBasis.cut seg.1,lim,(bo.mem kb).transitive _ ik,
      b,fixed,r.sy,r.base,dst.tr,cp⟩
  obtain ⟨δ,o,tr⟩ := ordinal_trace Z r.sy.iso dst.tr bo
  have id' := (tr.2 _ _ (cc.mark kx)).mp kb
  obtain ⟨loc,par⟩ := trace_location H cc r.order std g seg tr o id' bounds
  exact ⟨V,N,D,R,F,t,m,j,δ,loc,par,tr,id',o,cc,r⟩

end InfinitaryCombinatorics.Jensen.Morass
