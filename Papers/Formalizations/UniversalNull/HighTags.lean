import Formalizations.UniversalNull.PetalChain

/-! A disjoint block of fresh ordinal positions above the entire old support, even when it has limit order type. -/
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

include hw ia sk sc sub xs small in
theoremₛ fresh_above : ∃ f, M.IsSetInjectionFromTo pairs f A c ∧
    ∀ x α, ent x α f → ∀ β, M.mem β X → M.mem β α := by
  have ak := sk.2.1
  have oa := sc.1.1.mem sc.2.1
  have ik : M.IsInfiniteCardinal pairs w k :=
    ⟨sk.1,
      CantorMass.trans Z ia.2 (inc Z (oa.transitive.memberSubset ak))⟩
  have ac := sc.1.1.transitive _ sc.2.1 _ ak
  obtain_dep ⟨b,hb,xb⟩ := strict_bound Z (ZFC.cardinal_succ_regular_l pairs Z hw ik sc) ac sub xs
  obtainₛ Y,cut := ⟪α ∈ c | ¬ α ∈ b⟫
  have big : ¬ card Y k := by
    intro le
    have cover : M.IsUnionOfTwo c b Y := by
      intro x
      constructor
      · intro hx
        by_cases l : M.mem x b
        · exact .inl l
        exact .inr ((cut _).mpr ⟨hx,l⟩)
      exact fun t => t.elim (sc.1.1.transitive _ hb x) fun h => ((cut _).mp h).1
    exact ZF.cardinal_not_le_member_l pairs zf sc.1 sc.2.1
      (ZF.infinite_union_two_l pairs zf hw ik (ZF.cardinal_succ_bound_l pairs zf sc hb) le cover)
  obtain_dep ⟨f,ff,inj⟩ := CantorMass.trans Z (CantorMass.trans Z small
    (inc Z (sc.1.1.transitive.memberSubset ac))) (contains_successor Z sc big)
  have inside : M.MemberSubset Y c := fun x hx => ((cut _).mp hx).1
  refine ⟨f,⟨⟨ff.1,ff.2.1,?_⟩,inj⟩,?_⟩
  · intro x hx
    obtain_dep ⟨α,hy,xa⟩ := ff.2.2 _ hx
    exact ⟨α,inside _ hy,xa⟩
  intro x α xa β hβ
  obtain ⟨ha,out⟩ := (cut _).mp (ff.output_mem_of_pairMember xa)
  rcases sc.1.1.compare_eq_l Z.1 hb ha with rfl | ba | ab
  · exact xb _ hβ
  · exact (sc.1.1.mem ha).transitive _ ba _ (xb _ hβ)
  exact (out ab).elim

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
