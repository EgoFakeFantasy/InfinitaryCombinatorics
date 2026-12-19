import MorassHeightStage

/-! # One stage for the top schedule and all lower carriers

The input is an arbitrary small set. In the club construction it
will contain the smaller hull and the endpoint, so the bound
requests include that endpoint even when it is outside the hull.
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
set_predicate CombinedStage_d / combinedStage_m (ω A κ β U B W s X i Y) in M using I :=
  ⟪CarrierStage_d(ω,κ,U,U,B,W,s,X,i,Y) ∧
    ∀ η ∈ X, (Same_d(η,β) ∨ η ∈ β) → κ ∈ η → HeightStage_d(ω,A,κ,β,η,U,X,i,Y)⟫

namespace TopSpan
variable (top : TopSpan Z ω T A κ β U L B W E s p)
include top

theoremₛ later (h : CombinedStage_d (pairs Z) ω A κ β U B W s X i Y)
    (ij : M.MemberSubset i j) (sub : M.MemberSubset Y Q) :
    CombinedStage_d (pairs Z) ω A κ β U B W s X j Q :=
  ⟨h.1.mono top.ladder.src.toBasis ij sub,fun _ x m k => (h.2 _ x m k).mono top.arc ij sub⟩

theoremₛ combined (small : Few_d (pairs Z) κ X) :
    ∃ i, M.mem i κ ∧ ∀ Y, Hull_d U B s i p p Y →
      CombinedStage_d (pairs Z) ω A κ β U B W s X i Y := by
  let I := pairs Z
  have base := top.base
  have lad := top.ladder
  obtainₛ P, un := ⟪X ∪ κ⟫
  obtainₛ R, _rel, read := ⟪η, i ∈ P | (Same_d(η,β) ∨ η ∈ β) → κ ∈ η →
    ∀ Y, Hull_d(U,B,s,i,p,p,Y) → HeightStage_d(ω,A,κ,β,η,U,X,i,Y)⟫ using I
  obtain ⟨a,ak,h⟩ := base.stage_of_table un read small (by
    intro η _
    by_cases hb : η = β ∨ M.mem η β
    · by_cases kh : M.mem κ η
      · obtain ⟨i,ik,g⟩ := top.height_stage small hb kh
        exact ⟨i,ik,fun _ _ => g⟩
      exact ⟨ω,base.wk,fun _ m => (kh m).elim⟩
    exact ⟨ω,base.wk,fun m => (hb m).elim⟩) (by
      intro η _ i ik j jk ij g hb kh Y k
      obtain ⟨_,w⟩ := lad.at_seed ik
      have sub := (base.ord.mem jk).transitive _ ij
      exact (g hb kh _ w).mono top.arc sub (w.seed_mono k sub))
  obtain ⟨b,bk,u⟩ := lad.carrier_stage small lad.src top.std.1.2.2.1.1
  obtain ⟨i,ik,ai,bi⟩ := higher Z base.lim ak bk
  obtain ⟨_,g⟩ := lad.at_seed ak
  obtain ⟨_,v⟩ := lad.at_seed bk
  have sa := (base.ord.mem ik).transitive _ ai
  have sb := (base.ord.mem ik).transitive _ bi
  exact ⟨i,ik,fun _ k => ⟨(u _ v).mono lad.src.toBasis sb (v.seed_mono k sb),
    fun η m hb kh => (h η m hb kh _ g).mono top.arc sa (g.seed_mono k sa)⟩⟩

end TopSpan

end InfinitaryCombinatorics.Jensen.Morass
