import Formalizations.UniversalNull.ProjectedDigits
import Formalizations.UniversalNull.CheckedMarks
import Formalizations.UniversalNull.CheckedHom

/-! Projection comparison and the action on regular opens are preserved by the check map. -/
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

include Z Z' inj full in
theoremₛ checked_projection_digits (ag : ProjectedDigits_d M w X₀ X₁ h q) :
    ProjectedDigits_d N₁ (ι w) (ι X₀) (ι X₁) (ι h) (ι q) := by
  rintro a b ab n hn i hi j hj I' J' m d ⟨p,pj,t,ti,pt⟩
  obtain_dep ⟨a,b,ab₀,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 ι inj full ab
  obtain_dep ⟨n,hn₀,rfl⟩ := (full _ _).mp hn
  obtain_dep ⟨i,hi₀,rfl⟩ := (full _ _).mp hi
  obtain_dep ⟨j,hj₀,rfl⟩ := (full _ _).mp hj
  obtain_dep ⟨I,m₀,rfl⟩ := (checked_mark Z Z' ι inj full).mp m
  obtain_dep ⟨J,d₀,rfl⟩ := (checked_mark Z Z' ι inj full).mp d
  obtain_dep ⟨p,t,pt₀,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 ι inj full pt
  have near := ag _ _ ab₀ _ hn₀ _ hi₀ _ hj₀ _ _ m₀ d₀ ⟨p,(im).mp pj,t,(im).mp ti,pt₀⟩
  constructor
  · intro l hl
    obtain_dep ⟨l,hl₀,rfl⟩ := (full _ _).mp hl
    exact (near.1 _ hl₀).imp (fun h => (im).mpr h) (congrArg ι)
  intro l hl
  obtain_dep ⟨l,hl₀,rfl⟩ := (full _ _).mp hl
  exact (near.2 _ hl₀).imp (fun h => (im).mpr h) (congrArg ι)

include Z Z' inj full pq in
theoremₛ checked_pull_relation (emb : Embedding_d pairs B q K₃ H₀ o K H L Y)
    (base : Forest.Regular_d M B R K H o) :
    ∀ X X', Entry_d N₁ X X' (ι L) → ∀ c, N₁.mem c X' → ∃ t, N₁.mem t X ∧ Entry_d N₁ c t (ι q) := by
  intro X X' xx c hc
  obtain_dep ⟨U,W,uw,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 ι inj full xx
  obtain_dep ⟨p,hp,rfl⟩ := (full _ _).mp hc
  have hb := ((base.1 _).mp (emb.1.function.output_mem_of_pairMember uw)).1 _ hp
  obtain_dep ⟨r,_,pr⟩ := pq.1.2.2 _ hb.1
  exact ⟨ι r,(im).mpr ((read_pull Z pq ((emb.2.1 _ _).mp uw).2 pr).mp hp),(edge _ _ _).mp pr⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
