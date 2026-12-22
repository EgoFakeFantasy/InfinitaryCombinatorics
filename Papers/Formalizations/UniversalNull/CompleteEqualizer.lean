import Formalizations.UniversalNull.Preservation

/-! Equality of two complete maps is itself closed under all internally indexed joins, meets and complements. -/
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

open Compression BooleanZF
theoremₛ complete_equalizer (alg : Cba_d pairs D V o)
    (first : Cbh_d pairs A R z D V o f) (second : Cbh_d pairs A R z D V o g) :
    ∃ Q, Old_d pairs A R z Q ∧
      ∀ x, M.mem x Q ↔ M.mem x A ∧ ∀ y, ent x y f → ent x y g := by
  obtainₛ Q,read := ⟪x ∈ A | ∀ y, entry_sat_l(x,y,f) → entry_sat_l(x,y,g)⟫
  have sub : M.MemberSubset Q A := fun _ hx => ((read _).mp hx).1
  have agree x (hx : M.mem x Q) := ((read x).mp hx).2
  refine ⟨Q,⟨sub,?_,?_,?_⟩,read⟩
  · intro E eq s sup
    refine (read _).mpr ⟨sup.1,?_⟩
    intro y sy
    obtain_dep ⟨v,hv,sv⟩ := second.function.2.2 s sup.1
    have ea : M.MemberSubset E A := fun _ h => sub _ (eq _ h)
    obtain ⟨u,l⟩ := first.sup _ _ _ ea sup sy
    obtain ⟨u',l'⟩ := second.sup _ _ _ ea sup sv
    have hy := first.function.output_mem_of_pairMember sy
    have yv := l v hv (fun i t ie it => u' i t ie (agree i (eq _ ie) t it))
    have vy := l' y hy (by
      intro i t ie it
      obtain_dep ⟨t',_,it'⟩ := first.function.2.2 i (ea _ ie)
      have e := second.function.1.2 _ _ _ (agree _ (eq _ ie) _ it') it
      exact e ▸ u i t' ie it')
    exact alg.order.antisymm _ _ hv hy vy yv ▸ sv
  · intro a ha b hb c meet
    refine (read _).mpr ⟨meet.1,?_⟩
    intro v cv
    obtain_dep ⟨x,_,ax⟩ := first.function.2.2 _ (sub _ ha)
    obtain_dep ⟨y,_,by'⟩ := first.function.2.2 _ (sub _ hb)
    obtain_dep ⟨t,_,ct⟩ := second.function.2.2 _ meet.1
    have m := second.meet _ _ _ _ _ _ (agree _ ha _ ax) (agree _ hb _ by') ct meet
    exact m.unique_l pairs alg.order (first.meet _ _ _ _ _ _ ax by' cv meet) ▸ ct
  intro a ha b neg
  refine (read _).mpr ⟨neg.1,?_⟩
  intro y by'
  obtain_dep ⟨x,_,ax⟩ := first.function.2.2 _ (sub _ ha)
  obtain_dep ⟨t,_,bt⟩ := second.function.2.2 _ neg.1
  have n := second.neg _ _ _ _ (agree _ ha _ ax) bt neg
  exact n.unique_l pairs alg.order (first.neg _ _ _ _ ax by' neg) ▸ bt

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
