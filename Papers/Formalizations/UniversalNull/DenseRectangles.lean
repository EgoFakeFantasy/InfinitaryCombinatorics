import Formalizations.UniversalNull.SampleSupport
import Formalizations.UniversalNull.CompatibleRead
import Formalizations.UniversalNull.RandomClopens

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
open Forest RandomInput Insertion
variable {Φ Ψ Λ Φ' Ψ' Λ' Z₀ Z₁ : M.Domain}
variable (ord : Cond_order_d M e J e) (names : FactorNames_d M e J A T t)
    (step : Two_step_d M e J e d A T N C K) (dst : Cond_order_d M C K C)
    (ro : Regular_d M C K D V z)
    (eval : Evaluates_d M w P e J d A C D L Λ) (hk : M.mem k w)

include Z dst ro in
theoremₛ event_rectangle (ev : RandomInput.Event_d M e J A C D L u W) (xw : M.mem x W) :
    ∃ y, Below_d M C K C y x ∧ ∃ h, M.mem h C ∧ ent y h K ∧
      ∃ p s, KPair_d M h p s ∧ Rect_d M e J A L u p s := by
  obtainₛ E,cut := ⟪a ∈ C | ∃ h ∈ C, entry_sat_l(a,h,K) ∧
    ∃ p s, kpair_sat_l(h,p,s) ∧ rect_sat_l(e,J,A,L,u,p,s)⟫
  obtain_dep ⟨U,op,read⟩ := ropen_closure_l zf dst E
  have xu := ev.2.2 U ((ro.1 _).mpr op) (by
    intro h hh p s hs r
    refine (read _).mpr ⟨hh,proper Z hh,?_⟩
    intro y yh
    exact ⟨y,below_refl_l dst yh.1 yh.2.1,(cut _).mpr ⟨yh.1,h,hh,yh.2.2,p,s,hs,r⟩⟩) _ xw
  obtain ⟨hx,nx,dense⟩ := (read _).mp xu
  obtain_dep ⟨y,yx,ye⟩ := dense x (below_refl_l dst hx nx)
  exact ⟨y,yx,((cut _).mp ye).2⟩

include Z ro in
theoremₛ positive_member (hl : M.mem l D) (nz : l ≠ z) :
    ∃ x, M.mem x C ∧ M.mem x l := by
  apply Classical.byContradiction
  intro bad
  exact nz (Z.1.eq_of_same_members l z fun x =>
    ⟨fun h => (bad ⟨x,(((ro.1 _).mp hl).1 _ h).1,h⟩).elim,fun h => (ro.2.1 _ h).elim⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
