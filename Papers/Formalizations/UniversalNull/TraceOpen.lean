import Formalizations.UniversalNull.TraceLayer
import Formalizations.UniversalNull.FastTable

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
open RandomInput

variable (J₀ : kpair_convention_l.Interpretation M) in
set_predicate OpenChoice_d / openChoice_m (O v F P w) bound in M using J₀ :=
  ⟪∃ X ∈ F, ∃ i ∈ w, kpair_sat_l(v,X,i) ∧ ∃ l ∈ w,
    Formula.satisfies_isSuccessor_iff(l,i) ∧ open_sat_l(w,P,O) ∧
      light_sat_l(w,P,l,O) ∧ X ⊆ O⟫

include hw in
theoremₛ uniform_open (null : ∀ X, M.mem X F → Null_d pairs w P X) :
    ∃ L, (∀ X, M.mem X F → ∀ i, M.mem i w → ∃ O, Answer_d M L X i O ∧
      ∃ l, M.mem l w ∧ M.SuccessorOf l i ∧ Open_d M w P O ∧
        Light_d pairs w P l O ∧ M.MemberSubset X O) ∧
    ∀ X i U V, Answer_d M L X i U → Answer_d M L X i V → U = V := by
  obtainₛ A,prodA := ⟪F × w⟫ using pairs
  obtainₛ B,powB := ⟪𝒫(P)⟫
  let ρ := (((Definable.nilEnv w).push w).push P).push F
  let φ : BinarySchema 3 := {code := closedₛ[openChoice_m_freeClosed] openChoice_m}
  have rule v O : φ.denote ρ v O ↔ OpenChoice_d pairs O v F P w :=
    readₛ openChoice_sat_l pairs Z.1 ((ρ.push v).push O)
  obtain_dep ⟨L,fnL,pick⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := A) (Y := B) (by
    intro v hv
    obtain_dep ⟨X,hX,i,hi,vp⟩ := (prodA v).mp hv
    obtain_dep ⟨l,sl,hl⟩ := hw.1.2 i hi
    obtain_dep ⟨O,op,small,sub⟩ := (null X hX).2 l hl
    exact ⟨O,(powB O).mpr op.1,(rule v O).mpr ⟨X,hX,i,hi,vp,l,hl,sl,op,small,sub⟩⟩)
  refine ⟨L,?_,?_⟩
  · intro X hX i hi
    obtain_dep ⟨v,vp⟩ := (pairs).total X i
    obtain_dep ⟨O,_,vo⟩ := fnL.2.2 v ((prodA v).mpr ⟨X,hX,i,hi,vp⟩)
    obtain_dep ⟨Y,_,j,_,vp',data⟩ := (rule v O).mp (pick v O vo)
    obtain_dep ⟨rfl,rfl⟩ := kpair_injective_l M vp vp'
    exact ⟨O,⟨v,vp,vo⟩,data⟩
  rintro X i U V ⟨v,vp,vu⟩ ⟨t,tp,tv⟩
  exact fnL.1.2 v U V vu ((kpair_unique_l M Z.1 tp vp) ▸ tv)

section
variable (M : Structure.{u})
set_predicate LayerRecord_d / layerRecord_m (F f L P Q T w v) in M :=
  ⟪∃ X ∈ F, ∃ α, entry_sat_l(X,α,f) ∧ ∃ i ∈ w, ∃ O, answer_sat_l(L,X,i,O) ∧
      ∃ n ∈ w, ∃ b ∈ T, layerKey_sat_l(v,α,i,n,b) ∧
        ∀ y, y ∈ b ↔ y ∈ Q ∧ CantorMass.inside_sat_l(P,O,n,y)⟫
end

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
