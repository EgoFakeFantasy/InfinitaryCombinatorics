import MorassFiniteRequests

/-! # All carrier tests at one and the same seed

At the endpoint and every earlier index we can now read the
combined stage directly with the entire hull as input.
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

theoremₛ LayerStage_d.collect (hw : M.IsOmega ω)
    (ask : Requests Z ω X (fun P => LayerStage_d (pairs Z) ω κ α P Y)) :
    LayerStage_d (pairs Z) ω κ α X Y := by
  constructor
  · intro b ba bx
    obtain ⟨_,m,h⟩ := (ask.mark hw bx).take hw
    exact h.1 b ba m
  obtain ⟨_,h⟩ := ask.take hw
  exact h.2

theoremₛ WitnessHull_d.all (h : WitnessHull_d (pairs Z) ω A κ β U B W s p i X)
    (top : TopSpan Z ω T A κ β U L B W E s p)
    (ext : ∀ z, M.mem z Q ↔ M.mem z X ∨ z = β) :
    CombinedStage_d (pairs Z) ω A κ β U B W s Q i X := by
  have arc := top.arc
  have hw := arc.hw
  have ask : Requests Z ω Q (fun D => CombinedStage_d (pairs Z) ω A κ β U B W s D i X) := by
    intro q fq qQ
    obtain ⟨r,g⟩ := slice_ex Z q X
    obtain ⟨D,sub,bd,v⟩ := h.2.2.2 r (ZF.finite_subset_l (pairs Z) Z fq g.left) g.right
    refine ⟨D,?_,v⟩
    intro z m
    rcases (ext _).mp (qQ _ m) with n|rfl
    · exact sub _ ((g _).mpr ⟨m,n⟩)
    exact bd
  refine ⟨CarrierStage_d.collect top.ladder.src.toBasis (ask.imply (fun _ g => g.1)),?_⟩
  intro η hx hb kh
  have req : Requests Z ω Q (fun D => HeightStage_d (pairs Z) ω A κ β η U D i X) :=
    (ask.mark hw hx).imply fun _ g => g.2.2 _ g.1 hb kh
  obtain ⟨_,r⟩ := req.take hw
  refine ⟨LayerStage_d.collect hw (req.imply (fun _ g => g.1)),r.2.1,?_⟩
  intro m
  obtain ⟨V,N,D,R,F,v,b,_⟩ := r.2.2 m
  exact ⟨V,N,D,R,F,v,b,CarrierStage_d.collect (arc.good b).toBasis
    (req.imply (fun _ g => (g.2.2 m).read arc v b))⟩

end InfinitaryCombinatorics.Jensen.Morass
