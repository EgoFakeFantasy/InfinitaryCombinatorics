import Formalizations.UniversalNull.CheckedBand
import Formalizations.UniversalNull.ProjectedDigits
import Formalizations.UniversalNull.StageColumnsSection
import Formalizations.UniversalNull.PriceColumns

/-! A generic base condition pays its principal column at full value. On that principal region, projected marks differ by at most one digit. -/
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
variable {α₀ β₀ γ₀ β₁ α₁ τ₀ τ₁ χ φ Ω : M.Domain}
variable (alg : Cba_d pairs B S z) (tab : Pricing.Table_d M w A B T)
    (hx : M.mem x A) (n : Mesh Z hw)

open Forest Insertion Samples.Disintegration

open RandomInput YesMetaZFC.SetTheory.InnerModel
variable {Ψ Φ : M.Domain}
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (table : ActualTable_d zf w B R b W t A T D F z V K Q X)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
local_alias "ip" => fun {N : Structure.{u}} (zz : N.Models ZFC) =>
  kpair_interpretation_l N zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))

include stage table in
theoremₛ column_digit {Γ : M.Domain → Prop} (gs : Generic_d M B R B Γ)
    (px : ent p x Φ) (gp : Γ p) (hm : M.mem m w) :
    ∃ U, Mark_d M X x m m U ∧ ∃ q, Γ q ∧ M.mem q U := by
  obtain_dep ⟨zz,e,G,v,inj,all,trace,law,read⟩ := actual_realizations Z stage table Γ gs
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ff,_,columns⟩ := stage
  obtain_dep ⟨_,_,_,_,_,_,_,tab⟩ := table
  obtain_dep ⟨_,Y,op,yx⟩ := (columns _ _).mp px
  have hx := ff.output_mem_of_pairMember px
  have ex := (image_member_l e inj all).mpr hx
  obtain_dep ⟨r,pay⟩ := law.1 _ ex
  obtain_dep ⟨i,_,mi⟩ := pay.1.1.2.2 _ ((image_member_l e inj all).mpr hm)
  have eq := (law.2.1 _ ex _ pay).2.2 _
    ((image_entry_iff_l e inj all (KP.exists_pair kp) zz.1 _ _ _).mp yx) _ _ mi
  have same := eq.1 ⟨e p,(trace _).mpr ⟨p,gp,rfl⟩,(image_member_l e inj all).mpr op.2.1⟩
  obtain_dep ⟨U,_,mu,_⟩ := tab x hx m hm m hm
  exact ⟨U,mu,(read _ hx _ pay _ hm _ hm _ mu).mpr (same ▸ mi)⟩

include Z in
theoremₛ below_principal (src : Cba_d pairs D V z) (part : PositivePart_d M D V z I J)
    (hi : M.mem i I) (rep : Rpr_d I J I i U) (pu : M.mem p U) : ent p i J := by
  obtainₛ W,cut := ⟪q ∈ I | entry_sat_l(q,i,V)⟫
  have op := principal_part Z src part ((part.1 _).mp hi).1 cut
  have iw := (cut i).mpr ⟨hi,src.order.refl _ ((part.1 _).mp hi).1⟩
  obtain ⟨hp,pi⟩ := (cut p).mp (rep.2.2 W op iw p pu)
  exact (part.2 _ _).mpr ⟨hp,hi,pi⟩

include Z in
theoremₛ projected_local {X₂ : M.Domain} (src : Cba_d pairs D V z)
    (part : PositivePart_d M D V z I J) (base : Forest.Regular_d M B R K H z)
    (pr : Projection_d pairs I J B R q) (sec : Section_d pairs I J B R q Φ)
    (same : ProjectedDigits_d M w X X₂ g q) (xy : ent x y g)
    (hm : M.mem m w) (ha : M.mem a w) (mark : Mark_d M X x m a L)
    (hk : M.mem L K) (pl : M.mem p L) (pi : ent p i Φ) (rep : Rpr_d I J I i U) :
    LocalDigit_d M w X₂ y m a U := by
  rintro l hl W mw ⟨v,vw,vu⟩
  have vi := below_principal Z src part (sec.1.output_mem_of_pairMember pi) rep vu
  obtain_dep ⟨r,hr,vr⟩ := pr.1.2.2 _ (rep.1.1 _ vu).1
  have rp := (sec.2.2 _ _ _ _ vr pi).mp vi
  have op := (base.1 _).mp hk
  have rl := op.2.1 _ _ (op.1 _ pl).1 ⟨hr,proper Z hr,rp⟩ pl
  exact same x y xy m hm a ha l hl L W mark mw ⟨v,vw,r,rl,vr⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
