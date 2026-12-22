import Formalizations.UniversalNull.ReadingColours
import Formalizations.UniversalNull.MatrixCapture

/-! One template index and copies below it, avoiding any later small collection of positions. The structural colour is independent of the given matrix. -/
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
variable (prep : Prepared pairs w a B R D S)
    (sk : Ground.Level_d pairs a k) (sc : M.IsCardinalSuccessor pairs c k)

structure Catalogue (I₀ : kpair_convention_l.Interpretation M)
    (a k c B D F L U : M.Domain) : Prop where
  serial : M.IsSetFunctionFromTo I₀ F B a
  distinct : ∀ d, M.mem d D → ∀ p q r, M.mem p d → M.mem q d → ent p r F → ent q r F → p = q
  label : M.IsSetFunctionFromTo I₀ L D k
  supports : ∃ W, pow W c ∧ M.IsSetFunctionFromTo I₀ U D W
  small : ∀ d X, ent d X U → M.CardinalLessOrEqual I₀ X a

variable (M : Structure.{u}) in
set_predicate EarlierCopy_d / earlierCopy_m (L U s t δ q) in M :=
  ⟪q ∈ δ ∧ (∃ b, entry_sat_l(s,b,L) ∧ entry_sat_l(t,b,L)) ∧
    ∃ X Y, entry_sat_l(t,X,U) ∧ entry_sat_l(s,Y,U) ∧ X ⊆ δ ∧
      ∀ x, (x ∈ q ∧ x ∈ X) ↔ x ∈ δ ∧ x ∈ Y⟫

def CopiesBelow (I₀ : kpair_convention_l.Interpretation M)
    (a w B R D S F L U H d₀ δ s : M.Domain) : Prop :=
  ∀ A, M.MemberSubset A δ → M.CardinalLessOrEqual I₀ A a →
    ∃ q i t, M.MemberSubset A q ∧ M.mem i δ ∧ M.mem t D ∧ ent t d₀ S ∧
      EarlierCopy_d M L U s t δ q ∧ ReadsIndex_d M w B R H t i ∧ SameRow_d M w F H δ s i t

variable (cat : Catalogue pairs a k c B D F L U)

include prep sk sc cat in
theoremₛ row_reservoir (hd : M.mem d₀ D) (H : M.Domain) :
    ∃ δ s, M.mem δ c ∧ M.mem s D ∧ ent s d₀ S ∧ ReadsIndex_d M w B R H s δ ∧
      CopiesBelow pairs a w B R D S F L U H d₀ δ s := by
  obtain_dep ⟨f,ff,read⟩ := matrix_capture Z prep hd H c
  obtain_dep ⟨N,fn',col⟩ := reading_colours Z prep.omega prep.inf sk
    (fun _ h _ hp => (prep.sys.inside _ h _ hp).1) cat.serial cat.distinct cat.label ff H
  obtain_dep ⟨W,pw,fu⟩ := cat.supports
  obtainₛ V,fv,rel := ⟪U ∘ f⟫ via ff, fu
  obtain_dep ⟨δ,E,b,dc,db,⟨Y,dy,root⟩,more⟩ := petal_reservoir Z prep.omega prep.inf
    sk sc pw fv fn' (by
      intro i X ix
      obtain_dep ⟨_,s,_,sx⟩ := (rel _ _).mp ix
      exact cat.small _ _ sx)
  obtain_dep ⟨_,s,ds,sy⟩ := (rel _ _).mp dy
  refine ⟨δ,s,dc,ff.output_mem_of_pairMember ds,(read _ _ ds).1,(read _ _ ds).2,?_⟩
  intro A sub small
  obtain_dep ⟨q,qd,aq,i,id,_,ib,X,ix,xd,common⟩ := more A sub small
  obtain_dep ⟨_,t,it,tx⟩ := (rel _ _).mp ix
  have twin := col δ i s t b ds it db ib
  exact ⟨q,i,t,aq,id,ff.output_mem_of_pairMember it,(read _ _ it).1,
    ⟨qd,twin.1,X,Y,tx,sy,xd,fun x => (common x).symm.trans (root x)⟩,
    (read _ _ it).2,twin.2⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
