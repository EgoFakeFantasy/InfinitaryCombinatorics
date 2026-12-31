import Formalizations.UniversalNull.DiagramMarks
import Formalizations.UniversalNull.MergedTags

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

variable (M : Structure.{u}) in
set_predicate AddsTags_d / addsTags_m (B E X h r Y g s) in M :=
  ⟪X ⊆ Y ∧ (∀ j ∈ B, ∀ α, entry_sat_l(α,j,r) → entry_sat_l(α,j,s)) ∧
    ∀ p ∈ E, ∀ n α, entry_sat_l(p,n,h) → entry_sat_l(α,n,r) →
      ∃ l, entry_sat_l(p,l,g) ∧ entry_sat_l(α,l,s)⟫

variable (od : M.IsOrdinal δ) (oq : M.IsOrdinal q)
    (cut : ∀ z, (M.mem z q ∧ M.mem z X) ↔ (M.mem z δ ∧ M.mem z Y))
    (left : Or_subset_rank_d pairs X θ r₀) (right : Or_subset_rank_d pairs Y θ r₁)
    (low : M.MemberSubset X δ) (un : M.IsUnionOfTwo U X Y) (rank : Or_subset_rank_d pairs U η r)
variable (qd : M.mem q δ) (root : RootMarks_d M B r₀ q)
    (fits : FitsMarks_d M u θ E v h B L) (merged : MergedTags_d M E h r₀ r₁ r g)

include od oq cut left right un rank qd root fits in
theoremₛ shared_mark (hj : M.mem j B) : ∃ α, ent α j r₀ ∧ ent α j r₁ ∧ ent α j r := by
  obtain_dep ⟨α,_,aj⟩ := left.2.1.2 _ (fits.1 _ hj)
  exact ⟨α,aj,union_prefix Z od oq cut left right un rank qd (root _ hj _ aj) aj⟩

include od oq cut left right un rank qd root fits merged in
theoremₛ merge_fits (empty : ∀ x, ¬ M.mem x u) (ux : M.mem u X) :
    FitsMarks_d M u η E v g B L ∧ AddsTags_d M B E X h r₀ U g r ∧ AddsTags_d M B E Y h r₁ U g r := by
  have marks := fun j (hj : M.mem j B) => shared_mark Z od oq cut left right un rank qd root fits hj
  have tag p (hp : M.mem p E) n α (pn : ent p n h) (au : M.mem α U)
      (an : ent α n r₀ ∨ ent α n r₁) : ∃ l, ent p l g ∧ ent α l r := by
    obtain_dep ⟨l,_,al⟩ := rank.2.1.1.1.2.2 _ au
    exact ⟨l,(merged _ _).mpr ⟨hp,n,pn,α,al,an⟩,al⟩
  have xu : M.MemberSubset X U := fun x hx => (un _).mpr (.inl hx)
  have yu : M.MemberSubset Y U := fun x hx => (un _).mpr (.inr hx)
  refine ⟨⟨?_,?_,?_⟩,⟨xu,?_,fun p hp n α pn an =>
    tag p hp n α pn (xu _ (left.2.1.1.1.input_mem_of_pairMember an)) (.inl an)⟩,
    yu,?_,fun p hp n α pn an =>
    tag p hp n α pn (yu _ (right.2.1.1.1.input_mem_of_pairMember an)) (.inr an)⟩
  · intro j hj
    obtain_dep ⟨α,_,_,aj⟩ := marks _ hj
    exact rank.2.1.1.1.output_mem_of_pairMember aj
  · obtain_dep ⟨p,hp,pu,top⟩ := fits.2.1
    exact ⟨p,hp,(merged _ _).mpr ⟨hp,u,pu,u,least_rank Z empty (xu _ ux) rank,
      .inl (least_rank Z empty ux left)⟩,top⟩
  · intro j hj l lj x hx xl
    obtain_dep ⟨α,a₀,a₁,aj⟩ := marks _ hj
    obtain_dep ⟨_,n,xn,β,bl,bn⟩ := (merged _ _).mp xl
    have ba := (rank_order Z rank bl aj).mp lj
    exact fits.2.2 j hj n (bn.elim (fun e => (rank_order Z left e a₀).mpr ba)
      (fun e => (rank_order Z right e a₁).mpr ba)) x hx xn
  · intro j hj β bj
    obtain_dep ⟨α,a₀,_,aj⟩ := marks _ hj
    exact left.2.1.1.2 _ _ _ a₀ bj ▸ aj
  intro j hj β bj
  obtain_dep ⟨α,_,a₁,aj⟩ := marks _ hj
  exact right.2.1.1.2 _ _ _ a₁ bj ▸ aj

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
