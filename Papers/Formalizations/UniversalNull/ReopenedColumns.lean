import Formalizations.UniversalNull.CheckedRealizations
import Formalizations.UniversalNull.ProjectedDigits
import Formalizations.UniversalNull.SectionRestrict
import Formalizations.UniversalNull.CheckedFloor

/-! Read an old column on an arbitrary new panel. Extend the voters only to construct readings, then drop back to the checked algebra. -/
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
open YesMetaZFC.SetTheory.InnerModel Samples.Disintegration
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (ι : M.Domain → N₁.Domain)
    (inj : Function.Injective ι) (full : ∀ q v, N₁.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "tar" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l ι inj full (KP.exists_pair kp) Z'.1
local_alias "im" => image_member_l ι inj full
variable (seq : Nat → N₁.Domain) (surj : Function.Surjective seq)

include Z hw py stage table Z' inj full surj in
theoremₛ reopened_columns (hx : M.mem x D) (J' G' : N₁.Domain)
    (pg : Panel_d tar (ι K) (ι H) (ι z) J' G') :
    ∃ d, Column_d tar (ι w) J' G' (ι X₁) (ι x) d := by
  obtain_dep ⟨ord,_,top,base,ba,names,_,step,_,_,_,_,_,_,_,reg,_⟩ := stage
  have real := checked_realizations Z hw py Z' ι inj full ord step reg top names table
  obtain_dep ⟨_,_,_,_,_,_,_,tab⟩ := table
  have nat := image_omega_kp_l ι inj full zf (ZF.modelsKP (ZFC.models_zf_l Z')) hw
  have ord' := image_cond_order_l kp Z'.1 ι inj full ord
  obtain_dep ⟨K',H',z',fam,emp,order,ba'⟩ := ropen_completion_l (ZFC.models_zf_l Z') ord'
  have eq := Z'.1.eq_of_same_members z' (ι z) (fun p =>
    iff_of_false (emp p) ((checked_opens Z Z' ι inj full base).1 p))
  subst z'
  have base' : Forest.Regular_d N₁ (ι B) (ι R) K' H' (ι z) := ⟨fam,emp,order⟩
  obtain_dep ⟨l,inc,id,_⟩ := open_inclusion Z Z' ι inj full ord base ba base' ba'
  obtain_dep ⟨F',panel,keep⟩ := extend_panel Z' nat (transfer_finite_boolean Z Z' ι inj full ba).1
    (Forest.finitary Z' ba') inc pg
  obtain_dep ⟨d,col⟩ := column_exists Z' seq surj ord' nat base' ba'
    (checked_table Z Z' ι inj full base base' tab) ((im).mpr hx) real panel
  refine ⟨d,restrict_column Z' ?_ panel pg (fun j hj Y hy => keep _ _ (id _ hy) _ hj)
    ((im).mpr hx) col⟩
  intro a ha n hn k hk Y m
  obtain ⟨a,ha₀,rfl⟩ := (full _ _).mp ha
  obtain ⟨n,hn₀,rfl⟩ := (full _ _).mp hn
  obtain ⟨k,hk₀,rfl⟩ := (full _ _).mp hk
  obtain ⟨Y,my,rfl⟩ := (checked_mark Z Z' ι inj full).mp m
  exact (im).mpr (mark_mem tab ha₀ hn₀ hk₀ my)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
