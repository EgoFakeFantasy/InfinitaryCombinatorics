import Formalizations.UniversalNull.OrbitEmbedding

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
open Support Insertion Compression
variable {Φ Ψ Λ : M.Domain} (src : BooleanZF.Cba_d pairs B T o) (dst : BooleanZF.Cba_d pairs A R z)
    (hom : BooleanZF.Cbh_d pairs B T o A R z F) (inj : ∀ x y t, ent x t F → ent y t F → x = y)
    (base : ∀ x, M.mem x d ↔ M.mem x B ∧ x ≠ o)
    (part : ∀ y, M.mem y E ↔ M.mem y Q ∧ y ≠ z)
    (im : ∀ y, M.mem y Q ↔ ∃ x, ent x y F)
variable (act : Action_d pairs B T G I) (big : Action_d pairs A R H U)

include hom act big in
theoremₛ orbit_map_of_lift (ff : fn Ψ G H) (onto : ∀ h, M.mem h H ↔ ∃ g, ent g h Ψ)
    (comm : ∀ g h, ent g h Ψ → ∀ p q x y, ent p q g → ent p x F → ent q y F → ent x y h) :
    OrbitMap_d pairs G H F := by
  intro x y xy v
  constructor
  · rintro ⟨h,hh,yv⟩
    obtain_dep ⟨g,gh⟩ := (onto _).mp hh
    have ag := (act.1 _ (ff.input_mem_of_pairMember gh)).1.1.1
    obtain_dep ⟨u,hu,xu⟩ := ag.2.2 _ (hom.function.input_mem_of_pairMember xy)
    obtain_dep ⟨t,_,ut⟩ := hom.function.2.2 _ hu
    have eq := (big.1 _ hh).1.1.1.1.2 _ _ _ (comm _ _ gh _ _ _ _ xu xy ut) yv
    exact ⟨u,⟨g,ff.input_mem_of_pairMember gh,xu⟩,eq ▸ ut⟩
  rintro ⟨u,⟨g,hg,xu⟩,uv⟩
  obtain_dep ⟨h,hh,gh⟩ := ff.2.2 _ hg
  exact ⟨h,hh,comm _ _ gh _ _ _ _ xu xy uv⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
