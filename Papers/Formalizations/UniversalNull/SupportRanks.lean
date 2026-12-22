import Formalizations.UniversalNull.PetalBounds
import YesMetaZFC.SetTheory.Card.BoundedComparison
import YesMetaZFC.SetTheory.Ord.SubsetRank

/-! Supports are placed by their ordinal order type. Restriction uses the internal subset rank in YesMetaZFC. -/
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

include oc sk in
theoremₛ support_rank (sub : M.MemberSubset X c) (small : card X a) :
    ∃ θ r, M.mem θ k ∧ Or_subset_rank_d pairs X θ r := by
  obtain_dep ⟨θ,r,rank⟩ := or_subset_rank_l pairs zf oc sub
  obtainₛ f,ff,_inv := ⟪invₛ(r)⟫ via rank.2.1
  have size := CantorMass.trans Z (show card θ X from ⟨f,ff.1⟩) small
  refine ⟨θ,r,?_,rank⟩
  rcases KP.ordinal_trichotomy_l kp rank.1 sk.1.1 with eq | lt | gt
  · exact (ZF.cardinal_not_le_member_l pairs zf sk.1 sk.2.1 (eq ▸ size)).elim
  · exact lt
  exact (ZF.cardinal_not_le_member_l pairs zf sk.1 sk.2.1
    (CantorMass.trans Z (inc Z (rank.1.transitive.memberSubset gt)) size)).elim

include sk in
theoremₛ rank_size (hθ : M.mem θ k) (rank : Or_subset_rank_d pairs X θ r) : card X a :=
  CantorMass.trans Z ⟨r,rank.2.1.1⟩ (ZF.cardinal_succ_bound_l pairs zf sk hθ)

include oc in
theoremₛ unique_rank (sub : M.MemberSubset X c)
    (left : Or_subset_rank_d pairs X θ r) (right : Or_subset_rank_d pairs X η s) :
    r = s ∧ θ = η := by
  have same : r = s := by
    apply left.2.1.1.1.1.1.eq_of_pairMember_iff Z.1 right.2.1.1.1.1.1
    intro x i
    have cut v : M.mem v X ↔ M.mem v X ∧ M.mem v c := ⟨fun h => ⟨h,sub _ h⟩,And.left⟩
    constructor
    · intro xi
      obtain_dep ⟨j,_,xj⟩ := right.2.1.1.1.2.2 _ (left.2.1.1.1.input_mem_of_pairMember xi)
      exact (or_subset_rank_restrict_l pairs zf oc cut left right xi xj).symm ▸ xj
    intro xi
    obtain_dep ⟨j,_,xj⟩ := left.2.1.1.1.2.2 _ (right.2.1.1.1.input_mem_of_pairMember xi)
    exact or_subset_rank_restrict_l pairs zf oc cut left right xj xi ▸ xj
  subst s
  refine ⟨rfl,Z.1.eq_of_same_members _ _ ?_⟩
  intro i
  exact ⟨fun h => (left.2.1.2 _ h).elim fun _ p =>
    right.2.1.1.1.output_mem_of_pairMember p.2,fun h => (right.2.1.2 _ h).elim fun _ p =>
    left.2.1.1.1.output_mem_of_pairMember p.2⟩

include Z in
theoremₛ rank_order (rank : Or_subset_rank_d pairs X θ r) (xi : ent x i r) (yj : ent y j r) :
    M.mem i j ↔ M.mem x y := by
  refine (rank.2.2 _ _ yj i).trans ⟨?_,
    fun h => ⟨x,rank.2.1.1.1.input_mem_of_pairMember xi,h,xi⟩⟩
  rintro ⟨v,_,vy,vi⟩
  exact rank.2.1.1.2 _ _ _ vi xi ▸ vy

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
