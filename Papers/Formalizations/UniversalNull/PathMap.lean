import Formalizations.UniversalNull.CutAdjoints
import Formalizations.UniversalNull.PathReduction

/-! The relative probabilities of two subalgebras are tested on their positive parts. Path maps are restrictions of the same Boolean map on the ambient algebra. -/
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
open BooleanZF Compression Insertion Support
variable {A' B' T' H' V' D' Q' C' U' S' b' c' R' X' Y' z' f' g' h' I' : M.Domain}
variable (alg : Cba_d pairs H T z) (left : Old_d pairs H T z Q)
    (mid : Old_d pairs H T z A) (sub : M.MemberSubset Q A)
    (lo : PositiveCarrier_d pairs Q T z D V b) (hi : PositiveCarrier_d pairs A T z C S c)
    (big : PositiveCarrier_d pairs H T z U R u)
    (pr : CutAdjoint_d pairs C S D V f) (pg : CutAdjoint_d pairs U R C S g)
    (ph : CutAdjoint_d pairs U R D V h)
open Forest Samples

section
variable (I₀ : kpair_convention_l.Interpretation M)

set_predicate OrderPair_d / orderPair_m (T z Q A D V b C S c f) in M using I₀ :=
  ⟪positiveCarrier_sat_l(Q,T,z,D,V,b) ∧ positiveCarrier_sat_l(A,T,z,C,S,c) ∧
    cutAdjoint_sat_l(C,S,D,V,f)⟫

set_predicate PricesOver_d / pricesOver_m (w T z Q A) in M using I₀ :=
  ⟪∀ D V b C S c f, OrderPair_d(T,z,Q,A,D,V,b,C,S,c,f) → fa_sat_l(w,D,V,b,C,S,f)⟫

set_predicate PathMap_d / pathMap_m (w T z Q A T₁ z₁ Q₁ A₁ F) in M using I₀ :=
  ⟪∀ D V b C S c f D₁ V₁ b₁ C₁ S₁ c₁ f₁,
    OrderPair_d(T,z,Q,A,D,V,b,C,S,c,f) → OrderPair_d(T₁,z₁,Q₁,A₁,D₁,V₁,b₁,C₁,S₁,c₁,f₁) →
    ∃ L I, (∀ x y, entry_sat_l(x,y,L) ↔ x ∈ D ∧ entry_sat_l(x,y,F)) ∧
      (∀ x y, entry_sat_l(x,y,I) ↔ x ∈ C ∧ entry_sat_l(x,y,F)) ∧
      limitFace_sat_l(D,V,b,C,S,f,D₁,V₁,C₁,S₁,f₁,L,I) ∧
      stateSquare_sat_l(w,D,V,b,C,S,f,D₁,V₁,b₁,C₁,S₁,f₁,L,I)⟫
end

include alg left mid sub in
theoremₛ order_pair (live : ∃ p, M.mem p H ∧ p ≠ z) :
    ∃ D V b C S c f, OrderPair_d pairs T z Q A D V b C S c f := by
  obtain_dep ⟨D,V,b,l⟩ := positive_carrier Z alg left live
  obtain_dep ⟨C,S,c,r⟩ := positive_carrier Z alg mid live
  obtain_dep ⟨f,a⟩ := cut_adjoint Z alg left mid sub l r
  exact ⟨D,V,b,C,S,c,f,l,r,a⟩

include alg left mid in
theoremₛ order_pair_unique (one : OrderPair_d pairs T z Q A D V b C S c f)
    (other : OrderPair_d pairs T z Q A D' V' b' C' S' c' f') :
    D = D' ∧ V = V' ∧ b = b' ∧ C = C' ∧ S = S' ∧ c = c' ∧ f = f' := by
  have base := closed_algebra Z alg left
  obtain ⟨rfl,rfl,rfl⟩ := carrier_unique Z one.1 other.1 base
  obtain ⟨rfl,rfl,rfl⟩ := carrier_unique Z one.2.1 other.2.1 (closed_algebra Z alg mid)
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,cut_adjoint_unique Z one.1 one.2.2 base other.2.2⟩

include alg left mid in
theoremₛ prices_of_pair (one : OrderPair_d pairs T z Q A D V b C S c f)
    (price : Fa_d pairs w D V b C S f) : PricesOver_d pairs w T z Q A := by
  intro D' V' b' C' S' c' f' other
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := order_pair_unique Z alg left mid one other
  exact price

include alg left mid in
theoremₛ prices_down (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (live : ∃ p, M.mem p H ∧ p ≠ z) (all : PricesOver_d pairs w T z Q H) :
    PricesOver_d pairs w T z Q A := by
  intro D V b C S c f a
  obtain_dep ⟨U,R,u,r⟩ := positive_carrier Z alg (whole_old Z H T z) live
  obtain_dep ⟨g,pg⟩ := cut_adjoint Z alg mid (whole_old Z H T z) mid.1 a.2.1 r
  obtain_dep ⟨h,ph⟩ := cut_adjoint Z alg left (whole_old Z H T z) left.1 a.1 r
  have comp := cut_adjoint_compose Z a.1 a.2.2 pg ph (closed_algebra Z alg left)
  exact fa_shrink Z (part_order Z alg left.1 a.1.1) (part_order Z alg mid.1 a.2.1.1)
    a.2.2.1 a.1.2.2.1 a.1.2.2.2 enum onto (part_order Z alg (fun _ h => h) r.1)
    pg.1 ph.1 comp (all _ _ _ _ _ _ _ ⟨a.1,r,ph⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
