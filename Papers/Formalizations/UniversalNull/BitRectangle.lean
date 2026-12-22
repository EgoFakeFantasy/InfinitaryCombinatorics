import Formalizations.UniversalNull.BitSplit
import Formalizations.UniversalNull.RelativeWord
import CantorCompact
import CantorThreshold

/-! Compactness gives a uniform horizontal decision level over a clopen family of sections. -/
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
local_alias "plus" => M.IsOrdinalAddition pairs
variable {x₀ x₁ y₀ y₁ z₀ z₁ : M.Domain}

section
variable (M : Structure.{u})
set_predicate RectBelow_d / rectBelow_m (w P f g U A X) in M :=
  ⟪CantorMass.clopen_sat_l(w,P,A) ∧ CantorMass.clopen_sat_l(w,P,X) ∧
    ∀ z ∈ P, ∀ x ∈ A, ∀ y ∈ X, bitRead_sat_l(w,f,z,x) → bitRead_sat_l(w,g,z,y) → z ∈ U⟫

set_predicate RectBase_d / rectBase_m (w P f g U H B) in M :=
  ⟪∀ x, x ∈ B ↔ x ∈ P ∧ ∃ A X, x ∈ A ∧ X ∈ H ∧ RectBelow_d(w,P,f,g,U,A,X)⟫
end

include Z in
theoremₛ rect_base (w P f g U H : M.Domain) : ∃ B, RectBase_d M w P f g U H B := by
  obtainₛ B,cut := ⟪x ∈ P | ∃ A X, x ∈ A ∧ X ∈ H ∧ rectBelow_sat_l(w,P,f,g,U,A,X)⟫
  exact ⟨B,cut⟩

theoremₛ rect_base_open (base : RectBase_d M w P f g U H B) : CantorMass.Open_d M w P B := by
  refine ⟨fun _ e => ((base _).mp e).1,?_⟩
  intro x hx
  obtain_dep ⟨_,A,X,ha,hX,rect⟩ := (base x).mp hx
  obtain_dep ⟨n,hn,dec⟩ := rect.1.2
  exact ⟨n,hn,fun u hu eq => (base u).mpr ⟨hu,A,X,dec x ha u hu eq,hX,rect⟩⟩

include Z hw py in
theoremₛ uniform_base (base : RectBase_d M w P f g U H B) (cc : Clopen_d M w P C)
    (sub : M.MemberSubset C B) :
    ∃ n, M.mem n w ∧ Decided_d M P C n ∧ ∀ a, M.mem a C →
      ∃ A X, M.mem X H ∧ RectBelow_d M w P f g U A X ∧ Inside_d M P A n a := by
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  obtainₛ I,cut := ⟪A ∈ Q | ∃ X ∈ H, rectBelow_sat_l(w,P,f,g,U,A,X)⟫
  have cl A (ha : M.mem A I) : Clopen_d M w P A :=
    ((cut A).mp ha).2.elim fun _ e => e.2.1
  obtain_dep ⟨J,fj,ji,cover⟩ := compact_piece Z hw py cc
    (fun A h => open_of_clopen (cl A h)) (by
      intro x hx
      obtain_dep ⟨_,A,X,ha,hX,rect⟩ := (base x).mp (sub x hx)
      exact ⟨A,(cut A).mpr ⟨(pq A).mpr rect.1.1,X,hX,rect⟩,ha⟩)
  obtain_dep ⟨m,hm,all⟩ := decide_family Z hw fj (fun A e => cl A (ji A e))
  obtain_dep ⟨l,hl,dec⟩ := cc.2
  obtain_dep ⟨n,hn,mn,ln⟩ := join_nat Z hw hm hl
  refine ⟨n,hn,fun x hx u hu eq => dec x hx u hu (trim ln eq),?_⟩
  intro a ha
  obtain_dep ⟨A,hA,aa⟩ := cover a ha
  obtain_dep ⟨_,X,hX,rect⟩ := (cut A).mp (ji A hA)
  exact ⟨A,X,hX,rect,fun x hx eq => all A hA a aa x hx (trim mn eq)⟩

include Z in
theoremₛ universal_fibre (w P h U : M.Domain) :
    ∃ V, ∀ t, M.mem t V ↔ M.mem t P ∧ ∀ z, M.mem z P → BitRead_d M w h z t → M.mem z U := by
  obtainₛ V,cut := ⟪t ∈ P | ∀ z ∈ P, bitRead_sat_l(w,h,z,t) → z ∈ U⟫
  exact ⟨V,cut⟩

include hw py in
theoremₛ fibre_light (hl : M.mem l w) (inj : M.IsSetInjectionFromTo pairs h w w)
    (light : Light_d pairs w P l U)
    (spec : ∀ t, M.mem t V ↔ M.mem t P ∧ ∀ z, M.mem z P → BitRead_d M w h z t → M.mem z U) :
    Light_d pairs w P l V := by
  intro X cx sub
  obtain_dep ⟨Y,pre⟩ := bit_pull Z w P h X
  apply (bit_tiny Z hw py inj hl pre cx).mpr
  apply light Y (bit_clopen Z hw py inj.1 pre cx)
  intro z hz
  obtain_dep ⟨hp,t,ht,b⟩ := (pre z).mp hz
  exact ((spec t).mp (sub t ht)).2 z hp b

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
