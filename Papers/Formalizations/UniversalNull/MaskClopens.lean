import Formalizations.UniversalNull.JointComparison

/-! The old mask algebra supplies every clopen of a random input, including its reinterpretation on the new reals of the extension. -/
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

include hw py onto stage basis mask in
theoremₛ complete_mask : Cbh_d pairs I₀ J₀ z D V z h₀ := by
  obtain_dep ⟨u,v,G,ck,cl,tab,ff,map⟩ := mask
  obtain_dep ⟨rand,old,ground,data,book,_⟩ := basis
  obtain_dep ⟨ord,_,top,base,_,names,_,step,big,_,_,_,_,pr,coord,reg,alg,emb,_⟩ := stage
  exact (absolute_random Z ord step big reg alg pr coord base emb hw py names
    book rand old ck cl tab ff map ground data enum onto top).1

include hw py onto stage basis mask in
theoremₛ mask_clopen (ui : ent U i Ψ) : ∃ a, ent a i h₀ := by
  have hom := complete_mask Z hw py enum onto stage basis mask
  obtain_dep ⟨u,v,G,ck,cl,tab,ff,map⟩ := mask
  obtain_dep ⟨rand,old,ground,data,book,_⟩ := basis
  have st := stage
  obtain_dep ⟨ord,hb,top,_,_,names,_,step,big,_,_,_,_,_,_,reg,alg,_,_,cm,_⟩ := st
  obtain ⟨cu,hi,_⟩ := cm.2 _ _ ui
  by_cases pos : ∃ x, M.mem x U
  swap
  · rw [empty_clopen_event Z hw alg reg.2.1 cm ui pos]
    exact ⟨z,hom.zero⟩
  have mu := meas_open Z hw py (open_of_clopen cu)
  obtain_dep ⟨a,op,ua⟩ := event_of_meas Z hw rand mu
  obtain_dep ⟨d,hd,ad⟩ := ff.2.2 _ ((old.1 _).mpr op)
  refine ⟨a,?_⟩
  suffices eq : d = i from eq ▸ ad
  apply equal_by_sections Z ord step big reg alg hw py names enum onto hd hi
  intro Ω gen
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  have gb := gen.upward _ _ gp hb (top _ (gen.proper _ gp).1)
  obtain_dep ⟨ι,chk,all,inj⟩ := check_map_l ord zf gen gb
  obtain_dep ⟨A',va⟩ := name_value_l (R := R) (z := B) (U := Ω) names.1
  obtain_dep ⟨T',vt⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.1
  obtain_dep ⟨P',vp⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.2.1
  have zz := preserves_zfc_l ord Z gen
  have law := checked_law Z zz ι inj all hw py
  have nat := law.1
  have random := Prefix.read_full_random Z ord gen ι hw py names inj all hb gb va vt vp
  obtain_dep ⟨U',ex⟩ := RandomInput.expand zz (ι w) P' (ι U)
  have cut := (expand_clopen zz nat (law.2 _ random.2.1.1).1 (check_clopen ι inj all cu) ex).1
  have core := closed_expansion ((image_member_l ι inj all).mpr ((book _).mpr (clopen_closed cu))) ex
  obtain_dep ⟨d',_,rep⟩ := event_of_meas zz nat random
    (meas_open zz nat random.2.1.1 (open_of_clopen cut))
  have read := core_section Z ord step big reg gen va vt gb ι inj all chk hw py
    book vp rand ck cl tab ff map random nat ad mu ua core rep
  intro s'
  exact (read _).symm.trans ((rep _).trans
    (clopen_hits Z hw py ord gen va vt gb stage vp ι chk inj all enum onto nat random ui pos ex s').symm)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
