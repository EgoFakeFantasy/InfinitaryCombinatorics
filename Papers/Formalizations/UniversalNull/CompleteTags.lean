import Formalizations.UniversalNull.NumberTop
import Formalizations.UniversalNull.HighTags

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
variable (ia : M.IsInfiniteCardinal pairs w a)
    (sc : M.IsCardinalSuccessor pairs c k) (sub : M.MemberSubset X c)
    (xs : card X a) (small : card A a)

section
variable (M : Structure.{u})
set_predicate PartialTags_d / partialTags_m (X A z N) in M :=
  ⟪(∀ α x, entry_sat_l(α,x,N) → α ∈ X ∧ x ∈ A ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(x,z)) ∧
    ∀ α x y, entry_sat_l(α,x,N) → entry_sat_l(α,y,N) → Formula.satisfies_extensionalEq_iff_eq(x,y)⟫

set_predicate HighExtension_d / highExtension_m (X N Y G) in M :=
  ⟪X ⊆ Y ∧ (∀ α ∈ Y, α ∉ X → ∀ β ∈ X, β ∈ α) ∧
    ∀ α ∈ X, ∀ x, entry_sat_l(α,x,G) ↔ entry_sat_l(α,x,N)⟫
end

include hw ia sk sc sub xs small in
theoremₛ complete_tags (partialNames : PartialTags_d M X A z N) :
    ∃ Y G, M.MemberSubset Y c ∧ card Y a ∧ HighExtension_d M X N Y G ∧ NamesTop_d M Y A z G := by
  obtain_dep ⟨f,⟨ff,inj⟩,above⟩ := fresh_above Z hw sk ia sc sub xs small
  obtainₛ B,ran := ⟪ranₛ(f)⟫ via ff.1, ff.2.1
  obtainₛ Y,un := ⟪X ∪ B⟫
  have bc : M.MemberSubset B c := by
    intro α hα
    obtain_dep ⟨x,xa⟩ := (ran _).mp hα
    exact ff.output_mem_of_pairMember xa
  have xy : M.MemberSubset X Y := fun t ht => (un _).mpr (.inl ht)
  have clean α x (xa : ent x α f) (ha : M.mem α X) : False :=
    KP.mem_irrefl_d kp α (above _ _ xa _ ha)
  have high α (ha : M.mem α Y) (out : ¬ M.mem α X) : ∀ β, M.mem β X → M.mem β α := by
    obtain_dep ⟨x,xa⟩ := (ran _).mp (((un _).mp ha).resolve_left out)
    exact above _ _ xa
  obtainₛ S,sum := ⟪Y ∪ A⟫
  obtainₛ G,_gr,rule := ⟪α,x ∈ S | entry_sat_l(α,x,N) ∨ (entry_sat_l(x,α,f) ∧ ¬ x = z)⟫ using pairs
  have old α (ha : M.mem α X) x : ent α x G ↔ ent α x N := by
    refine (rule _ _).trans ⟨fun h => h.2.2.resolve_right (fun t => clean _ _ t.1 ha),?_⟩
    exact fun ax => ⟨(sum _).mpr (.inl (xy _ ha)),(sum _).mpr (.inr
      (partialNames.1 _ _ ax).2.1),.inl ax⟩
  have tiny := ZF.infinite_union_two_l pairs zf hw ia xs (CantorMass.trans Z (family_size Z ff ran) small) un
  refine ⟨Y,G,fun t ht => ((un _).mp ht).elim (sub t) (bc t),tiny,⟨xy,high,old⟩,?_,?_,?_⟩
  · intro α x ax
    rcases ((rule _ _).mp ax).2.2 with prev | ⟨xa,nz⟩
    · obtain ⟨ha,hx,ne⟩ := partialNames.1 _ _ prev
      exact ⟨xy _ ha,hx,ne⟩
    exact ⟨(un _).mpr (.inr ((ran _).mpr ⟨x,xa⟩)),ff.input_mem_of_pairMember xa,nz⟩
  · intro α x y ax ay
    by_cases ha : M.mem α X
    · exact partialNames.2 _ _ _ ((old _ ha _).mp ax) ((old _ ha _).mp ay)
    exact inj _ _ _ (((rule _ _).mp ax).2.2.resolve_left (fun t => ha (partialNames.1 _ _ t).1)).1
      (((rule _ _).mp ay).2.2.resolve_left (fun t => ha (partialNames.1 _ _ t).1)).1
  intro x hx nz
  obtain_dep ⟨α,_,xa⟩ := ff.2.2 _ hx
  have ay := (un _).mpr (.inr ((ran _).mpr ⟨x,xa⟩))
  exact ⟨α,(rule _ _).mpr ⟨(sum _).mpr (.inl ay),(sum _).mpr (.inr hx),.inr ⟨xa,nz⟩⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
