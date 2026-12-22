import Formalizations.UniversalNull.ProjectedMeans
import Formalizations.UniversalNull.BoundedTower

/-! Naturality of section integration under a projection of the bases. The two given integrals may be presented by unrelated panels. -/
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
    (old : RandomStage_d pairs w P B₀ R₀ b₀ K₃ H₀ o A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ K₀ E₀ F₀ G₀ k₀ Ψ₁ Φ₁)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (pq : Projection_d pairs B R B₀ R₀ q)
    (sec : Section_d pairs B R B₀ R₀ q Δ)
    (path : InputPath_d pairs K₀ E₀ o Φ₁ Ψ₁ D V z Φ Ψ Δ h)
open Samples Samples.Mesh Samples.Pricing Samples.Average Birth
variable {Q₀ : M.Domain}
    (table₀ : ActualTable_d zf w B₀ R₀ b₀ W₀ t₀ A₀ T₀ K₀ F₀ o E₀ K₃ Q₀ X₀)
    (table : ActualTable_d zf w B R b W t A T D F z V K Q X₁)
open Samples.Disintegration
variable (emb : Embedding_d pairs B q K₃ H₀ o K H L Y)
    (cost : Charge_d pairs w K₃ H₀ o σ) (paid : Charge_d pairs w K H o τ)
    (margin : Marginal_d M L σ τ)
    (price : Charge_d pairs w K₀ E₀ o u) (rate : Charge_d pairs w D V o v)
    (source : SectionIntegral_d pairs w K₃ H₀ o σ X₀ u)
    (target : SectionIntegral_d pairs w K H o τ X₁ v)

include hw py onto old stage pq sec path table₀ table emb cost paid margin price rate source target in
theoremₛ projected_integral : Marginal_d M h u v := by
  have same := projected_digits Z hw py enum onto old stage pq sec path table₀ table
  have real := actual_realizations Z old table₀
  obtain_dep ⟨ord,_,_,reg,ba,_⟩ := old
  obtain_dep ⟨_,_,_,base,_⟩ := stage
  have eq := Z.1.eq_of_same_members z o (fun a => iff_of_false (base.2.1 a) (reg.2.1 a))
  subst z
  obtain_dep ⟨_,_,_,_,_,_,_,tab⟩ := table₀
  obtain_dep ⟨J,I,N,F,pan,tr,uf,agree,cols⟩ := target
  obtain_dep ⟨G,pg,lift⟩ := project_panel Z ba emb.1 pan
  obtain_dep ⟨a,ca,read⟩ := table_charge Z enum onto ord hw reg ba tab real pg tr uf
  have test : SectionIntegral_d pairs w K₃ H₀ o σ X₀ a := by
    refine ⟨J,I,N,G,pg,tr,uf,?_,read⟩
    intro X r s xr ls
    obtain_dep ⟨x,hx,xx⟩ := emb.1.function.2.2 _ (cost.1.choose_spec.2.input_mem_of_pairMember xr)
    obtain_dep ⟨t,_,xt⟩ := paid.1.choose_spec.2.2.2 _ hx
    obtain_dep ⟨_,_,_,fp,lim⟩ := limits_exist Z hw uf K F
    obtain_dep ⟨b,_,xb⟩ := fp.2.2 _ hx
    have lb := lim _ _ xb
    obtain rfl := same_limit Z hw tr uf ls lb (fun j hj => lift _ hj _ _ xx)
    exact value_agreement Z (cost.2.1 _ _ xr).1 (paid.2.1 _ _ xt).1 (real_limit Z hw tr uf lb)
      (margin _ _ _ _ xx xr xt) (agree _ _ _ xt lb) hw
  intro x y r s xy xr ys
  have hx := price.1.choose_spec.2.input_mem_of_pairMember xr
  obtain_dep ⟨t,_,xt⟩ := ca.1.choose_spec.2.2.2 _ hx
  obtain_dep ⟨f,cf,mf⟩ := read _ _ xt
  obtain_dep ⟨g,cg,mg⟩ := cols _ _ ys
  have eq := projected_means Z hw pq base emb same pan pg lift tr uf xy cf cg mf mg
  have apart := separate_payoffs Z hx ord reg enum onto real
  have first := expected_unique Z hw cost (fun n hn => digit_cuts Z hw ba ⟨n,hn⟩ apart)
    (section_expected Z hw source xr) (section_expected Z hw test xt)
  exact value_agreement Z (price.2.1 _ _ xr).1 (ca.2.1 _ _ xt).1 (rate.2.1 _ _ ys).1 first eq hw

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
