import Formalizations.UniversalNull.MergedTags
import Formalizations.UniversalNull.LayoutBook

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

variable (od : M.IsOrdinal δ) (oq : M.IsOrdinal q)
    (cut : ∀ z, (M.mem z q ∧ M.mem z X) ↔ (M.mem z δ ∧ M.mem z Y))
    (left : Or_subset_rank_d pairs X θ r₀) (right : Or_subset_rank_d pairs Y θ r₁)
    (low : M.MemberSubset X δ) (un : M.IsUnionOfTwo U X Y) (rank : Or_subset_rank_d pairs U η r)
variable (good : Printable_d pairs w a k θ E v h)
    (both : MergedTags_d M E h r₀ r₁ r g)

include od oq cut left right low un rank good both in
theoremₛ merged_printable (hk : M.mem η k) : Printable_d pairs w a k η E v g := by
  refine ⟨hk,good.2.1,good.2.2.1,?_,?_,good.2.2.2.2.2⟩
  · intro p hp
    obtain_dep ⟨n,hn,pn⟩ := good.2.2.2.1 p hp
    obtain_dep ⟨α,hα,an⟩ := left.2.1.2 n hn
    obtain_dep ⟨l,hl,al⟩ := rank.2.1.1.1.2.2 _ ((un α).mpr (.inl hα))
    exact ⟨l,hl,(both _ _).mpr ⟨hp,n,pn,α,al,.inl an⟩⟩
  intro p hp y hy l _ pl yl
  obtain_dep ⟨_,n,pn,pos⟩ := (both _ _).mp pl
  obtain_dep ⟨_,m,ym,pos'⟩ := (both _ _).mp yl
  obtain rfl := original_position Z od oq cut left right low rank pos pos'
  obtain_dep ⟨_,_,either⟩ := pos
  have hn := either.elim (fun x => left.2.1.1.1.output_mem_of_pairMember x)
    (fun x => right.2.1.1.1.output_mem_of_pairMember x)
  exact good.2.2.2.2.1 _ hp _ hy _ hn pn ym

include un rank left right both in
theoremₛ merged_labels (hp : M.mem p E) (hx : TagList_d pairs a h r₀ N₀)
    (hy : TagList_d pairs a h r₁ N₁) (hn : TagList_d pairs a g r N) (α : M.Domain) :
    ent p α N ↔ ent p α N₀ ∨ ent p α N₁ := by
  rw [hn.2,hx.2,hy.2]
  constructor
  · rintro ⟨pa,l,pl,al⟩
    obtain_dep ⟨_,n,pn,β,bl,old⟩ := (both _ _).mp pl
    obtain rfl := rank.2.1.1.2 _ _ _ al bl
    exact old.elim (fun an => .inl ⟨pa,n,pn,an⟩) fun an => .inr ⟨pa,n,pn,an⟩
  have make (ha : M.mem α U) n (an : ent α n r₀ ∨ ent α n r₁) (pn : ent p n h) :
      ∃ l, ent p l g ∧ ent α l r := by
    obtain_dep ⟨l,_,al⟩ := rank.2.1.1.1.2.2 _ ha
    exact ⟨l,(both _ _).mpr ⟨hp,n,pn,α,al,an⟩,al⟩
  rintro (⟨pa,n,pn,an⟩ | ⟨pa,n,pn,an⟩)
  · exact ⟨pa,make ((un _).mpr (.inl (left.2.1.1.1.input_mem_of_pairMember an))) n (.inl an) pn⟩
  exact ⟨pa,make ((un _).mpr (.inr (right.2.1.1.1.input_mem_of_pairMember an))) n (.inr an) pn⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
