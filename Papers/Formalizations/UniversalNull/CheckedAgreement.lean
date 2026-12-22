import Formalizations.UniversalNull.ReplaceMoment
import Formalizations.UniversalNull.CheckedProjectionDigits
import Formalizations.UniversalNull.ReopenedColumns

/-! Both the mark comparison and the graph of transformed events are absolute for full membership embeddings. -/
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
open Forest Insertion YesMetaZFC.SetTheory.InnerModel
open Samples Samples.Pricing Samples.Average Samples.Disintegration Birth BooleanZF
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (ι : M.Domain → N₁.Domain)
    (inj : Function.Injective ι) (full : ∀ q v, N₁.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "tar" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l ι inj full (KP.exists_pair kp) Z'.1
local_alias "im" => image_member_l ι inj full


include Z Z' inj full in
theoremₛ checked_mark_agreement (ag : MarkAgreement_d M w T x U y) :
    MarkAgreement_d N₁ (ι w) (ι T) (ι x) (ι U) (ι y) := by
  rintro n hn i hi j hj I' J' m d ⟨p,pi,pj⟩
  obtain_dep ⟨n,hn₀,rfl⟩ := (full _ _).mp hn
  obtain_dep ⟨i,hi₀,rfl⟩ := (full _ _).mp hi
  obtain_dep ⟨j,hj₀,rfl⟩ := (full _ _).mp hj
  obtain_dep ⟨I,m₀,rfl⟩ := (checked_mark Z Z' ι inj full).mp m
  obtain_dep ⟨J,d₀,rfl⟩ := (checked_mark Z Z' ι inj full).mp d
  obtain_dep ⟨p,pi₀,rfl⟩ := (full _ _).mp pi
  have near := ag _ hn₀ _ hi₀ _ hj₀ _ _ m₀ d₀ ⟨p,pi₀,(im).mp pj⟩
  constructor
  · intro l hl
    obtain_dep ⟨l,hl₀,rfl⟩ := (full _ _).mp hl
    exact (near.1 _ hl₀).imp (im).mpr (congrArg ι)
  intro l hl
  obtain_dep ⟨l,hl₀,rfl⟩ := (full _ _).mp hl
  exact (near.2 _ hl₀).imp (im).mpr (congrArg ι)

include Z Z' inj full in
theoremₛ checked_mapped_marks
    (marks : ∀ x, M.mem x A → ∀ n, M.mem n w → ∀ k, M.mem k w → ∀ Y,
      Mark_d M U x n k Y ↔ ∃ X, Mark_d M T x n k X ∧ ent X Y h) :
    ∀ x, N₁.mem x (ι A) → ∀ n, N₁.mem n (ι w) → ∀ k, N₁.mem k (ι w) → ∀ Y,
      Mark_d N₁ (ι U) x n k Y ↔ ∃ X, Mark_d N₁ (ι T) x n k X ∧ Entry_d N₁ X Y (ι h) := by
  intro x hx n hn k hk Y
  obtain_dep ⟨x,hx₀,rfl⟩ := (full _ _).mp hx
  obtain_dep ⟨n,hn₀,rfl⟩ := (full _ _).mp hn
  obtain_dep ⟨k,hk₀,rfl⟩ := (full _ _).mp hk
  rw [checked_mark Z Z' ι inj full]
  constructor
  · rintro ⟨Y,m,rfl⟩
    obtain_dep ⟨X,t,xy⟩ := (marks _ hx₀ _ hn₀ _ hk₀ _).mp m
    exact ⟨ι X,(checked_mark Z Z' ι inj full).mpr ⟨X,t,rfl⟩,(edge _ _ _).mp xy⟩
  rintro ⟨X,t,xy⟩
  obtain_dep ⟨X,Y,xy₀,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 ι inj full xy
  obtain_dep ⟨X',t₀,e⟩ := (checked_mark Z Z' ι inj full).mp t
  exact ⟨Y,(marks _ hx₀ _ hn₀ _ hk₀ _).mpr ⟨X,inj e ▸ t₀,xy₀⟩,rfl⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
