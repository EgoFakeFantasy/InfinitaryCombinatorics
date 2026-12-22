import Formalizations.UniversalNull.TensorRegular
import Formalizations.UniversalNull.SpatialBook

/-! Simultaneous lifts indexed by the same prefix permutations
as the one-input action. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w) (fe : Finite_d pairs w E)
    (index : TapeIndex_d M w E J)
variable (cart : prod X w P) (fam : Family_d pairs w P X F)
    (single : UnaryBook_d pairs w P F π)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate TensorBook_d / tensorBook_m (w P E J F π ψ) in M using I₀ :=
  ⟪spatialBook_sat_l(w,P,F,ψ) ∧
    ∀ f h, entry_sat_l(f,h,ψ) → ∃ g, entry_sat_l(f,g,π) ∧ tensor_sat_l(w,P,E,J,g,h)⟫

include Z hw py fe index cart fam single in
theoremₛ tensor_book : ∃ ψ, TensorBook_d pairs w P E J F π ψ := by
  obtainₛ A,space := ⟪P ⟶ P⟫ using pairs
  obtainₛ B,un := ⟪F ∪ A⟫
  obtainₛ ψ,_rel,law := ⟪f,h ∈ B | ∃ g, entry_sat_l(f,g,π) ∧ tensor_sat_l(w,P,E,J,g,h)⟫ using pairs
  have use f h (fh : ent f h ψ) := ((law f h).mp fh).2.2
  refine ⟨ψ,⟨?_,?_,?_⟩,use⟩
  · intro f hf
    obtain_dep ⟨g,fg⟩ := single.1.1 f hf
    obtain_dep ⟨h,act⟩ := tensor Z hw py index (single.2 f g fg).1
    exact ⟨h,(law f h).mpr ⟨(un f).mpr (.inl hf),(un h).mpr (.inr ((space h).mpr act.1)),g,fg,act⟩⟩
  · intro f h fh
    obtain_dep ⟨g,fg,act⟩ := use f h fh
    have hf := (single.1.2.1 f g fg).1
    have move := single.2 f g fg
    obtain_dep ⟨n,hn,fp⟩ := (fam f).mp hf
    obtain_dep ⟨d,dp,rev⟩ := reverse_pieces Z fp
    obtain_dep ⟨v,other⟩ := unary_action Z hw py cart dp
    obtain_dep ⟨r,back⟩ := tensor Z hw py index other.1
    have twin := (unary_admissible Z hw py hn fp move dp rev other).1
    exact ⟨hf,r,tensor_admissible Z hw py fe index twin
      (unary_regular Z hw py hn fp move).2 (unary_regular Z hw py hn dp other).2 act back⟩
  intro f g j h i v fh gi jv comp x y z xy yz
  obtain_dep ⟨f₁,ff₁,left⟩ := use f h fh
  obtain_dep ⟨f₂,gf₂,right⟩ := use g i gi
  obtain_dep ⟨f₃,jf₃,last⟩ := use j v jv
  refine write_tracks Z hw py index (single.2 j f₃ jf₃).1 last (left.1.input_mem_of_pairMember xy)
    (right.1.output_mem_of_pairMember yz) ?_
  intro c hc a ha b hb ta tb
  obtain_dep ⟨d,hd,td⟩ := read_track Z py index c y
  exact single.1.2.2 f g j f₁ f₂ f₃ ff₁ gf₂ jf₃ comp a d b
    (left.2 x y xy c hc a ha d hd ta td) (right.2 y z yz c hc d hd b hb td tb)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
