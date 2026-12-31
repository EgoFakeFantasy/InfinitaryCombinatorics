import Formalizations.UniversalNull.DiagramMarks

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
set_predicate FirstPetal_d / firstPetal_m (B r₀ r₁ q δ m α β) in M :=
  ⟪m ∈ B ∧ entry_sat_l(α,m,r₀) ∧ entry_sat_l(β,m,r₁) ∧ α ∉ q ∧ β ∉ δ ∧
    ∀ j ∈ B, ∀ x y, entry_sat_l(x,j,r₀) → entry_sat_l(y,j,r₁) →
      (j ∈ m ↔ x ∈ q) ∧ (j ∈ m ↔ y ∈ δ)⟫

variable (od : M.IsOrdinal δ) (oq : M.IsOrdinal q)
    (cut : ∀ z, (M.mem z q ∧ M.mem z X) ↔ (M.mem z δ ∧ M.mem z Y))
    (left : Or_subset_rank_d pairs X θ r₀) (right : Or_subset_rank_d pairs Y θ r₁)
    (low : M.MemberSubset X δ)
variable (dc : M.mem δ c) (qd : M.mem q δ) (yc : M.MemberSubset Y c)
    (fits : FitsMarks_d M u θ E v h B L)

include Z oc in
theoremₛ before_gap (dc : M.mem δ c) (xd : M.mem x δ) (yc : M.mem y c) (out : ¬ M.mem y δ) :
    M.mem x y := by
  rcases oc.compare_eq_l Z.1 (oc.transitive _ dc _ xd) yc with rfl | xy | yx
  · exact (out xd).elim
  · exact xy
  exact (out ((oc.mem dc).transitive _ xd _ yx)).elim

include oc cut left right low dc qd fits in
theoremₛ first_petal (notRoot : ¬ RootMarks_d M B r₀ q) :
    ∃ m α β, FirstPetal_d M B r₀ r₁ q δ m α β := by
  have od := oc.mem dc
  have oq := od.mem qd
  obtainₛ F,read := ⟪j ∈ B | ∃ x, entry_sat_l(x,j,r₀) ∧ ¬ x ∈ q⟫
  have ne : ∃ m, M.mem m F := by
    apply Classical.byContradiction
    exact fun no => notRoot fun j hj x xj => Classical.byContradiction fun out =>
      no ⟨j,(read j).mpr ⟨hj,x,xj,out⟩⟩
  obtain_dep ⟨m,hm,least⟩ := KP.mem_minimal_exists_d kp ne
  obtain_dep ⟨mb,α,am,out⟩ := (read m).mp hm
  obtain_dep ⟨β,_,bm⟩ := right.2.1.2 _ (fits.1 _ mb)
  have low' := low _ (left.2.1.1.1.input_mem_of_pairMember am)
  have far := ((paired_positions Z od oq cut left right am bm).resolve_left (fun h => out h.2.1)).2
  refine ⟨m,α,β,mb,am,bm,out,far,?_⟩
  intro j hj x y xj yj
  have old : M.mem j m ↔ M.mem x q := by
    refine ⟨fun jm => Classical.byContradiction (fun n => least _ ((read _).mpr ⟨hj,x,xj,n⟩) jm),
      fun xq => (rank_order Z left xj am).mpr ?_⟩
    exact before_gap Z oc (oc.transitive _ dc _ qd) xq (oc.transitive _ dc _ low') out
  refine ⟨old,old.trans ?_⟩
  rcases paired_positions Z od oq cut left right xj yj with h | h
  · exact ⟨fun _ => h.2.2,fun _ => h.2.1⟩
  exact ⟨fun xq => (h.1 xq).elim,fun yd => (h.2 yd).elim⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
