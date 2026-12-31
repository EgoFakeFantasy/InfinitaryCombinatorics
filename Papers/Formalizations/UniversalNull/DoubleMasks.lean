import Formalizations.UniversalNull.MaskProduct
import Formalizations.UniversalNull.MaskClopens

/-! A generating intersection family for two independent random coordinates, retaining arbitrary ground events. -/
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
open Samples Samples.Pricing Samples.Average Samples.Mesh Birth BooleanZF
open Forest Insertion Samples.Disintegration RandomInput
variable {Φ Ψ Δ Θ Φ₁ Ψ₁ Δ₁ Θ₁ H₁ N₁ B₁ : M.Domain}
    {b₂ H₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ k₂ Ψ₂ Φ₂ z₂ I₂ J₂ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (stage₂ : RandomStage_d pairs w P I J b₂ K₂ H₂ z A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂)
variable {Q₂ u₂ Z₁ L₁ O₁ Ω φ κ : M.Domain}
    (table : ActualTable_d zf w B R b W t A T D F z V K Q X)
    (table₂ : ActualTable_d zf w I J b₂ W₂ t₂ A₂ T₂ D₂ F₂ z V₂ K₂ Q₂ X₂)
    (cols : PriceColumns_d pairs D V z I J K₂ H₂ z D₂ V₂ F₂ Φ₂ δ j)
open Prefix Compression
variable {I₀ J₀ h₀ h₂ Λ g₀ : M.Domain}
    (basis : CellBasis_d pairs w P N O I₀ J₀ z g₀ Λ Θ)
    (mask : MaskColumn_d pairs w P N I₀ Λ B R b t C S D h₀)
    (mask₂ : MaskColumn_d pairs w P N I₀ Λ I J b₂ t₂ C₂ S₂ D₂ h₂)

variable (Λ₀ : kpair_convention_l.Interpretation M) in
set_predicate MaskBox_d / maskBox_m (D V h₀ F D₂ V₂ h₂ j i k U c) in M using Λ₀ :=
  ⟪∃ x y d v t, entry_sat_l(i,x,h₀) ∧ entry_sat_l(U,y,F) ∧ BooleanZF.meet_sat_d(D,V,x,y,d) ∧
    entry_sat_l(k,v,h₂) ∧ entry_sat_l(d,t,j) ∧ BooleanZF.meet_sat_d(D₂,V₂,v,t,c)⟫

include hw py onto bs stage part stage₂ cols basis mask mask₂ in
theoremₛ double_masks :
    ∃ Q, M.MemberSubset Q D₂ ∧ StableMeets_d pairs D₂ V₂ Q ∧
      (∀ Y, Old_d pairs D₂ V₂ z Y → M.MemberSubset Q Y → M.MemberSubset D₂ Y) ∧
      (∀ x, Bsup_d pairs D₂ V₂ D₂ x → M.mem x Q) ∧
      ∀ d, M.mem d Q → ∃ i k U, MaskBox_d pairs D V h₀ F D₂ V₂ h₂ j i k U d := by
  obtain_dep ⟨A',E',o',src,pp⟩ := bs
  have left := stage_generated Z hw py src pp stage enum onto
  have f₀ := complete_mask Z hw py enum onto stage basis mask
  have f₂ := complete_mask Z hw py enum onto stage₂ basis mask₂
  have st := stage
  have st' := stage₂
  obtain_dep ⟨_,_,_,_,ba,_,_,_,_,_,_,_,_,_,_,_,alg,emb,_,_,_,_,read⟩ := st
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,alg₂,_⟩ := st'
  have right := stage_generated Z hw py alg part stage₂ enum onto
  obtain_dep ⟨L,sub,stable,rect,l,r,top⟩ := mask_product Z ba basis.2.2.1 alg f₀ emb.1
    (Q := K) (fun _ h => h) (fun _ _ _ _ _ m => m.1) (fun _ h => h.1)
  obtain_dep ⟨Q,sub',closed,rect',l',r',full⟩ := mask_product Z alg basis.2.2.1 alg₂ f₂ cols.2.1 sub stable top
  refine ⟨Q,sub',closed,?_,full,?_⟩
  · intro Y old qy
    obtain_dep ⟨M₀,cl,mem⟩ := complete_preimage Z cols.2.1 old
    have lm : M.MemberSubset L M₀ := by
      intro a ha
      obtain_dep ⟨d,_,ad⟩ := cols.2.1.function.2.2 _ (sub _ ha)
      exact (mem _ _ ad).mpr (qy _ (r' _ _ ha ad))
    have dm : M.MemberSubset D M₀ := by
      apply left.2.2.2 M₀ cl
      · intro p x _ _ px
        obtain_dep ⟨_,U,_,ux⟩ := (read _ _).mp px
        exact lm _ (r _ _ (emb.1.function.input_mem_of_pairMember ux) ux)
      intro U x ux
      obtain_dep ⟨i,ix⟩ := mask_clopen Z hw py enum onto stage basis mask ux
      exact lm _ (l _ _ ix)
    apply right.2.2.2 Y old
    · intro p x hp hd px
      exact (mem _ _ ((cols.2.2.2.2.2 _ hp _).mp px)).mp (dm _ hd)
    intro U x ux
    obtain_dep ⟨k,kx⟩ := mask_clopen Z hw py enum onto stage₂ basis mask₂ ux
    exact qy _ (l' _ _ kx)
  intro d hd
  obtain_dep ⟨k,a,v,t,ha,kv,at',mt⟩ := rect' _ hd
  obtain_dep ⟨i,U,x,y,_,ix,uy,m⟩ := rect _ ha
  exact ⟨i,k,U,x,y,a,v,t,ix,uy,m,kv,at',mt⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
