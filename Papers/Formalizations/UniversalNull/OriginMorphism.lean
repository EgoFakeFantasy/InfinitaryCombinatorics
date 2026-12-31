import Formalizations.UniversalNull.OriginSerial
import Formalizations.UniversalNull.PushedFit

/-! The morphism from the initial condition preserves the common tag, including when a target serial has several names. -/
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
variable {θ θ₀ θ₁ Δ Λ Γ Ψ Φ Ω Θ : M.Domain}
variable (oc : M.IsOrdinal c) (sk : M.IsCardinalSuccessor pairs k a)
variable {F₀ F₁ N₀ N₁ R₀ R₁ D₀ D₁ H₀ H₁ h₀ h₁ v₀ v₁ : M.Domain}
variable (col : M.IsSetInjectionFromTo pairs Λ D k)
variable (idx : ∀ i, M.mem i I ↔ Layout_d pairs c u Λ i)
open Forest RandomInput Insertion Samples
variable (single : ∀ x, M.mem x E ↔ x = u)
    (diag : ∀ x y, ent x y v ↔ M.mem x E ∧ y = x)
    (empty : ∀ x, ¬ M.mem x u)

include single diag empty in
theoremₛ origin_morphism
    (reg : Regular_d M E v A T z) (alg : BooleanZF.Cba_d pairs A T z)
    (old : TaggedTop_d pairs E v A T z f) (uf : ent u E f)
    (dst : Placed_d pairs c u Λ j d X θ r B S h W)
    (fits : FitsMarks_d M u θ B S h I Q)
    (base : BooleanZF.Cba_d pairs K L o) (num : TaggedTop_d pairs B S K L o g) :
    ∃ F, BooleanZF.Cbh_d pairs A T z K L o F ∧ (∀ x y p, ent x p F → ent y p F → x = y) ∧
      KeepsTags_d M v v f r h g F := by
  obtain_dep ⟨q,hq,qu,top⟩ := fits.2.1
  obtain_dep ⟨a,ha,qa⟩ := num.1.1.2.2 _ hq
  obtain_dep ⟨F,hom,inj⟩ := one_top_lift Z single diag (symbol_order single diag)
    reg alg base ha (num.2.1 _ _ qa)
  refine ⟨F,hom,inj,?_⟩
  rintro α x y ⟨p,n,px,_,an⟩ xy
  have pe := (single p).mp (old.1.1.input_mem_of_pairMember px)
  have ae := (single α).mp ((diag _ _).mp an).1
  subst p α
  have eq := old.1.1.1.2 _ _ _ px uf
  subst x
  have ge : ∀ t, M.mem t A → ent t E T := by
    intro t ht
    exact (reg.2.2 _ _).mpr ⟨ht,old.1.1.output_mem_of_pairMember uf,
      fun x hx => (((reg.1 _).mp ht).1 _ hx).1⟩
  have ya := hom.function.output_mem_of_pairMember xy
  have high := lift_greatest Z hom alg base xy ge
  obtain_dep ⟨b,by'⟩ := num.2.2.1 _ ya (fun e => old.2.1 _ _ uf (inj _ _ _ (e ▸ xy) hom.zero))
  have le := (num.2.2.2 _ _ _ _ by' qa).mp (top _ (num.1.1.input_mem_of_pairMember by'))
  have eq' := base.order.antisymm _ _ ha ya (high _ ha) le
  exact ⟨q,u,eq' ▸ qa,qu,least_rank Z empty dst.2.2.1 dst.2.2.2.2⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
