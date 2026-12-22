import Formalizations.UniversalNull.PlacedTemplate

/-! Merge two placements of the same tag list. A shared ordinal has the same earlier position in either layout, and all old root positions survive in the union. -/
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

section
variable (M : Structure.{u})

set_predicate OldPosition_d / oldPosition_m (r₀ r₁ r l n) in M :=
  ⟪∃ α, entry_sat_l(α,l,r) ∧ (entry_sat_l(α,n,r₀) ∨ entry_sat_l(α,n,r₁))⟫

set_predicate MergedTags_d / mergedTags_m (E h r₀ r₁ r g) in M :=
  ⟪∀ p l, entry_sat_l(p,l,g) ↔ p ∈ E ∧ ∃ n, entry_sat_l(p,n,h) ∧ OldPosition_d(r₀,r₁,r,l,n)⟫
end

variable (od : M.IsOrdinal δ) (oq : M.IsOrdinal q)
    (cut : ∀ z, (M.mem z q ∧ M.mem z X) ↔ (M.mem z δ ∧ M.mem z Y))
    (left : Or_subset_rank_d pairs X θ r₀) (right : Or_subset_rank_d pairs Y θ r₁)
    (low : M.MemberSubset X δ) (un : M.IsUnionOfTwo U X Y) (rank : Or_subset_rank_d pairs U η r)

include od oq cut left right low rank in
theoremₛ original_position (one : OldPosition_d M r₀ r₁ r l n)
    (two : OldPosition_d M r₀ r₁ r l m) : n = m := by
  obtain_dep ⟨α,al,a⟩ := one
  obtain_dep ⟨β,bl,b⟩ := two
  obtain rfl := rank.2.1.1.2 _ _ _ al bl
  have cross {i j} (ai : ent α i r₀) (aj : ent α j r₁) :=
    common_position Z od oq cut left right (low _ (left.2.1.1.1.input_mem_of_pairMember ai)) ai aj
  rcases a with a | a <;> rcases b with b | b
  · exact left.2.1.1.1.1.2 _ _ _ a b
  · exact cross a b
  · exact (cross b a).symm
  exact right.2.1.1.1.1.2 _ _ _ a b

include od oq cut left right un rank in
theoremₛ union_prefix (qd : M.mem q δ) (aq : M.mem α q) (ax : ent α n r₀) :
    ent α n r₁ ∧ ent α n r := by
  have root z : (M.mem z q ∧ M.mem z X) ↔ M.mem z q ∧ M.mem z U := by
    refine ⟨fun h => ⟨h.1,(un _).mpr (.inl h.2)⟩,fun h => ⟨h.1,?_⟩⟩
    exact ((un z).mp h.2).elim (fun p => p) fun p =>
      ((cut z).mpr ⟨od.transitive _ qd _ h.1,p⟩).2
  exact ⟨root_rank Z od oq cut left right aq ax,root_rank Z oq oq root left rank aq ax⟩

include rank in
theoremₛ merge_tags (E h r₀ r₁ : M.Domain) :
    ∃ g, M.IsSetRelation pairs g ∧ MergedTags_d M E h r₀ r₁ r g := by
  obtainₛ C,sum := ⟪E ∪ η⟫
  obtainₛ g,gr,read := ⟪p,l ∈ C | p ∈ E ∧ ∃ n, entry_sat_l(p,n,h) ∧
    oldPosition_sat_l(r₀,r₁,r,l,n)⟫ using pairs
  refine ⟨g,gr.1,fun p l => (read p l).trans ⟨fun h => h.2.2,?_⟩⟩
  rintro ⟨hp,n,pn,α,al,an⟩
  exact ⟨(sum _).mpr (.inl hp),(sum _).mpr (.inr (rank.2.1.1.1.output_mem_of_pairMember al)),
    hp,n,pn,α,al,an⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
