import Formalizations.UniversalNull.KeyTube
import Formalizations.UniversalNull.RandomStage
import Formalizations.UniversalNull.ActualTable

/-! Every cylinder avoiding the all-ones path fixes an entire unary key. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open RandomInput
variable {Φ Ψ Λ Ξ Δ Θ Φ₁ Ψ₁ Λ₁ Δ₁ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}
open Forest Insertion Samples.Pricing
variable {B₀ R₀ K₃ H₀ C₀ S₀ f₀ F₀ G₀ k₀ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (adm : Admissible_d pairs w P h l)
    (table : ActualTable_d zf w B R b W t A T D F z V K Q X₁)
open BooleanZF Samples Samples.Mesh Birth
variable {χ π Γ χ₀ : M.Domain}
open Prefix Support

include hw py in
theoremₛ tube_as_cell (hn : M.mem n w) (cap : Tube_d M P n a A)
    (off : ¬ M.mem w A) : KeyCell_d pairs w P A := by
  have wo := hw.isOrdinal kp
  have small : ¬ M.MemberSubset n a := by
    intro sub
    exact off ((cap w).mpr ⟨(py w).mpr (fun _ h => h),fun i hi =>
      iff_of_true (sub i hi) (wo.transitive n hn i hi)⟩)
  obtain_dep ⟨k,kn,d,hd,j,hj,sj,ad⟩ := unary_find Z hw py hn small
  have jn : M.MemberSubset j n := by
    intro i hi
    rcases (sj i).mp hi with ik | eq
    · exact (wo.mem hn).transitive k kn i ik
    exact (Z.1.eq_of_same_members i k eq).symm ▸ kn
  have out : ¬ M.mem n j := fun h => KP.mem_irrefl_d kp n (jn n h)
  obtain_dep ⟨m,hm,sum⟩ := Prefix.offset Z hw hj hn out
  refine ⟨k,wo.transitive _ hn k kn,m,hm,d,hd,?_⟩
  intro y
  rw [cap y]
  constructor
  · rintro ⟨hy,ay⟩
    obtain_dep ⟨v,hv,vy⟩ := Prefix.strip Z hw py (link ad.1 (trim jn ay))
    exact ⟨hy,v,hv,⟨j,hj,sj,vy⟩,(Prefix.agreement Z hw hj hm sum ad vy).mpr ay⟩
  rintro ⟨hy,v,_,⟨l,_,sl,vy⟩,ag⟩
  have eq := Z.1.eq_of_same_members l j (fun i => (sl i).trans (sj i).symm)
  subst l
  exact ⟨hy,(Prefix.agreement Z hw hj hm sum ad vy).mp ag⟩

include Z in
theorem same_tubes (ca : Tube_d M P n a A) (cb : Tube_d M P n b B)
    (xa : M.mem x A) (xb : M.mem x B) : A = B := by
  have ab := link ((ca x).mp xa).2 (CantorMass.flip ((cb x).mp xb).2)
  apply Z.1.eq_of_same_members
  intro y
  rw [ca y,cb y]
  exact ⟨fun h => ⟨h.1,link (CantorMass.flip ab) h.2⟩,fun h => ⟨h.1,link ab h.2⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
