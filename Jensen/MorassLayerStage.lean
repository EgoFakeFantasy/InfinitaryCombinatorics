import MorassSupplyStage

/-! # Witnesses for all earlier heights

Uniformize higher small layers and upper bounds for bounded
families using the same ladder as for cut witnesses.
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

variable (I : kpair_convention_l.Interpretation M) in
set_predicate LayerStage_d / layerStageMorass_m (ω κ α X Y) in M using I :=
  ⟪(∀ b ∈ α, b ∈ X → AboveLayer_d(ω,κ,α,b) →
    ∃ η ∈ α, η ∈ Y ∧ b ∈ η ∧ SmallLayer_d(ω,κ,η)) ∧
    (¬ SmallLimit_d(ω,κ,α) → ∃ b ∈ α, b ∈ Y ∧ ¬ AboveLayer_d(ω,κ,α,b))⟫

theoremₛ LayerStage_d.mono (h : LayerStage_d (pairs Z) ω κ α X Y)
    (sub : M.MemberSubset Y P) : LayerStage_d (pairs Z) ω κ α X P := by
  constructor
  · intro b ba bx up
    obtain ⟨η,ha,hy,r⟩ := h.1 _ ba bx up
    exact ⟨η,ha,sub _ hy,r⟩
  intro no
  obtain ⟨b,ba,by',r⟩ := h.2 no
  exact ⟨b,ba,sub _ by',r⟩

namespace SeedLadder
variable (lad : SeedLadder Z ω κ U B W s p)
include lad

theoremₛ layers (small : Few_d (pairs Z) κ X) (ao : M.IsOrdinal α)
    (ka : M.mem κ α) (au : M.MemberSubset α U) :
    ∃ i, M.mem i κ ∧ ∀ Y, Hull_d U B s i p p Y → LayerStage_d (pairs Z) ω κ α X Y := by
  let I := pairs Z
  have base := lad.base
  obtainₛ T, un := ⟪X ∪ κ⟫
  obtainₛ R, _rel, read := ⟪b, i ∈ T | ∀ Y, Hull_d(U,B,s,i,p,p,Y) →
    AboveLayer_d(ω,κ,α,b) → ∃ η ∈ α, η ∈ Y ∧ b ∈ η ∧ SmallLayer_d(ω,κ,η)⟫ using I
  obtain ⟨a,ak,all⟩ := base.stage_of_table un read small (by
    intro b _
    by_cases up : AboveLayer_d I ω κ α b
    · obtain ⟨η,ha,d⟩ := up
      obtain ⟨i,ik,Y,h,hy⟩ := lad.src.initial_point base.lim lad.gen.2 (au _ ha)
      exact ⟨i,ik,fun _ k _ => ⟨η,ha,h.seed_mono k (sub_id _) _ hy,d⟩⟩
    exact ⟨ω,base.wk,fun _ _ m => (up m).elim⟩) (by
      intro b _ i ik j jk ij h Y k m
      obtain ⟨_,g⟩ := lad.at_seed ik
      obtain ⟨η,ha,hx,f⟩ := h _ g m
      exact ⟨η,ha,g.seed_mono k ((base.ord.mem jk).transitive _ ij) _ hx,f⟩)
  by_cases sm : SmallLimit_d I ω κ α
  · exact ⟨a,ak,fun _ k => ⟨fun b _ bx => all b bx _ k,fun no => (no sm).elim⟩⟩
  have bad : ∃ b, M.mem b α ∧ ¬ AboveLayer_d I ω κ α b := by
    apply Classical.byContradiction
    intro n
    exact sm ⟨ka,ao,fun b ba => Classical.byContradiction (fun u => n ⟨b,ba,u⟩)⟩
  obtain ⟨b,ba,bd⟩ := bad
  obtain ⟨d,dk,_,g,bx⟩ := lad.src.initial_point base.lim lad.gen.2 (au _ ba)
  obtain ⟨i,ik,ai,di⟩ := higher Z base.lim ak dk
  obtain ⟨_,u⟩ := lad.at_seed ak
  refine ⟨i,ik,?_⟩
  intro Y k
  constructor
  · intro z _ zx up
    obtain ⟨η,ha,hx,r⟩ := all _ zx _ u up
    exact ⟨η,ha,u.seed_mono k ((base.ord.mem ik).transitive _ ai) _ hx,r⟩
  exact fun _ => ⟨b,ba,g.seed_mono k ((base.ord.mem ik).transitive _ di) _ bx,bd⟩

end SeedLadder

end InfinitaryCombinatorics.Jensen.Morass
