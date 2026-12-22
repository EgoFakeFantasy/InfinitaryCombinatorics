import Formalizations.UniversalNull.SectionHom

/-! Transport and compose Boolean homomorphisms when only the finite operations are absolute. -/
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
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (ι : M.Domain → N₁.Domain)
    (inj : Function.Injective ι) (full : ∀ q v, N₁.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "target" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l ι inj full (KP.exists_pair kp) Z'.1
local_alias "im" => image_member_l ι inj full

include Z Z' inj full in
theoremₛ check_hom (hom : BooleanZF.Bh_d pairs A R z B S o F) :
    BooleanZF.Bh_d target (ι A) (ι R) (ι z) (ι B) (ι S) (ι o) (ι F) := by
  refine ⟨image_function_l ι inj full hom.function,(edge _ _ _).mp hom.zero,?_,?_⟩
  · intro x y d a b c xa yb dc m
    obtain_dep ⟨x,a,x₀,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 ι inj full xa
    obtain_dep ⟨y,b,y₀,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 ι inj full yb
    obtain_dep ⟨d,c,d₀,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 ι inj full dc
    exact Birth.checked_meet Z Z' ι inj full (hom.meet _ _ _ _ _ _ x₀ y₀ d₀ (reflect_meet Z Z' ι inj full m))
  intro x y a b xa yb n
  obtain_dep ⟨x,a,x₀,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 ι inj full xa
  obtain_dep ⟨y,b,y₀,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 ι inj full yb
  exact (transfer_imp Z Z' ι inj full).mp (hom.neg _ _ _ _ x₀ y₀ ((transfer_imp Z Z' ι inj full).mpr n))

theoremₛ finite_composite (left : BooleanZF.Bh_d pairs A R z B S o F)
    (right : BooleanZF.Bh_d pairs B S o D V b G) :
    ∃ H, BooleanZF.Bh_d pairs A R z D V b H ∧
      ∀ x y, ent x y H ↔ ∃ i, ent x i F ∧ ent i y G := by
  obtainₛ H,fh,rule := ⟪G ∘ F⟫ via left.function, right.function
  have read x y : ent x y H ↔ ∃ i, ent x i F ∧ ent i y G := (rule x y).trans
    ⟨And.right,fun ⟨i,xi,iy⟩ => ⟨left.function.input_mem_of_pairMember xi,i,xi,iy⟩⟩
  refine ⟨H,⟨fh,(read _ _).mpr ⟨o,left.zero,right.zero⟩,?_,?_⟩,read⟩
  · intro x y m p q n xp yq mn meet
    obtain_dep ⟨i,xi,ip⟩ := (read _ _).mp xp
    obtain_dep ⟨j,yj,jq⟩ := (read _ _).mp yq
    obtain_dep ⟨l,ml,ln⟩ := (read _ _).mp mn
    exact right.meet _ _ _ _ _ _ ip jq ln (left.meet _ _ _ _ _ _ xi yj ml meet)
  intro x y p q xp yq neg
  obtain_dep ⟨i,xi,ip⟩ := (read _ _).mp xp
  obtain_dep ⟨j,yj,jq⟩ := (read _ _).mp yq
  exact right.neg _ _ _ _ ip jq (left.neg _ _ _ _ xi yj neg)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
