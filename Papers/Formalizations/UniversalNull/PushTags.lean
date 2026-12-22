import Formalizations.UniversalNull.LayoutLift
import Formalizations.UniversalNull.CompleteTags

/-! Push all current tag values along a complete embedding before adding the new high tags. -/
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
variable (src : Placed_d pairs c u Λ i d X θ r E v h W)
    (ok : Printable_d pairs w a k θ E v h)
    (num : TaggedTop_d pairs E v K L o f)
    (hom : BooleanZF.Cbh_d pairs K L o A T z F)
    (inj : ∀ x y p, ent x p F → ent y p F → x = y)
    (ins : ∀ x, M.mem x Y ↔ M.mem x X ∨ x = β)

variable (M : Structure.{u}) in
set_predicate PushedTags_d / pushedTags_m (r h f F N) in M :=
  ⟪∀ α y, entry_sat_l(α,y,N) ↔ ∃ x, tagValue_sat_l(r,h,f,α,x) ∧ entry_sat_l(x,y,F)⟫

include src ok num hom inj in
theoremₛ push_tags : ∃ N, PartialTags_d M X A z N ∧ PushedTags_d M r h f F N := by
  obtainₛ C,sum := ⟪X ∪ A⟫
  obtainₛ N,_gr,graph := ⟪α,y ∈ C | ∃ x, tagValue_sat_l(r,h,f,α,x) ∧ entry_sat_l(x,y,F)⟫ using pairs
  have input α x (ax : TagValue_d M r h f α x) : M.mem α X := by
    obtain_dep ⟨_,_,_,_,an⟩ := ax
    exact src.2.2.2.2.2.1.1.1.input_mem_of_pairMember an
  have rule : PushedTags_d M r h f F N := by
    intro α y
    refine (graph _ _).trans ⟨fun h => h.2.2,?_⟩
    rintro ⟨x,ax,xy⟩
    exact ⟨(sum _).mpr (.inl (input _ _ ax)),(sum _).mpr (.inr
      (hom.function.output_mem_of_pairMember xy)),x,ax,xy⟩
  refine ⟨N,⟨?_,?_⟩,rule⟩
  · intro α y ay
    obtain_dep ⟨x,ax,xy⟩ := (rule _ _).mp ay
    refine ⟨input _ _ ax,hom.function.output_mem_of_pairMember xy,?_⟩
    obtain_dep ⟨_,_,px,_⟩ := ax
    exact fun eq => num.2.1 _ _ px (inj _ _ _ (eq ▸ xy) hom.zero)
  intro α a b aa ab
  obtain_dep ⟨x,ax,xa⟩ := (rule _ _).mp aa
  obtain_dep ⟨y,ay,yb⟩ := (rule _ _).mp ab
  obtain rfl := tag_value_unique Z src ok num ax ay
  exact hom.function.1.2 _ _ _ xa yb

theoremₛ more_positions (part : PartialTags_d M X A z N) (sub : M.MemberSubset X Y) :
    PartialTags_d M Y A z N :=
  ⟨fun _ _ e => ⟨sub _ (part.1 _ _ e).1,(part.1 _ _ e).2⟩,part.2⟩

include src ins in
theoremₛ high_tags (sent : PushedTags_d M r h f F N) (high : HighExtension_d M Y N U G)
    (read : ∀ α x, TagValue_d M s l g α x ↔ ent α x G) :
    KeepsTags_d M r h f s l g F := by
  intro α x y ax xy
  apply (read _ _).mpr
  have ax' := ax
  obtain_dep ⟨_,_,_,_,an⟩ := ax'
  have hx := src.2.2.2.2.2.1.1.1.input_mem_of_pairMember an
  exact (high.2.2 α ((ins _).mpr (.inl hx)) y).mpr ((sent _ _).mpr ⟨x,ax,xy⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
