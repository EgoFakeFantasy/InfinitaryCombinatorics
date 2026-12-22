import Formalizations.UniversalNull.MatrixCapture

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

/- Retain the specified positive table, including its behaviour on the
old conditions. The negative column is the relative forcing negation. -/
include Z in
theoremₛ decision_complement (ord : Cond_order_d M T R T)
    (down : ∀ p q, M.mem p T → M.mem q T → ent q p R → ∀ x, ent x p H → ent x q H)
    (w : M.Domain) : ∃ K, RowQuotient.Bits M w T R H K := by
  obtainₛ W,join := ⟪w ∪ T⟫
  obtainₛ K,_gr,no := ⟪x,p ∈ W | RowQuotient.negative_sat_l(T,R,H,x,p)⟫ using pairs
  have mem p (hp : M.mem p T) := (join p).mpr (.inr hp)
  refine ⟨K,ord.refl,ord.trans,?_,fun p hp x yes bad =>
    ((no x p).mp bad).2.2 p hp (ord.refl _ hp) yes,?_⟩
  · intro p q hp hq qp x
    refine ⟨down _ _ hp hq qp x,?_⟩
    intro bad
    obtain ⟨hx,_,off⟩ := (no _ _).mp bad
    exact (no x q).mpr ⟨hx,mem _ hq,fun r hr rq => off r hr (ord.trans _ _ _ hr hq hp rq qp)⟩
  intro p hp x hx
  by_cases yes : ∃ q, M.mem q T ∧ ent q p R ∧ ent x q H
  · obtain_dep ⟨q,hq,qp,onq⟩ := yes
    exact ⟨q,hq,qp,.inl onq⟩
  exact ⟨p,hp,ord.refl _ hp,.inr ((no _ _).mpr ⟨(join x).mpr (.inl hx),mem p hp,
    fun q hq qp onq => yes ⟨q,hq,qp,onq⟩⟩)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
