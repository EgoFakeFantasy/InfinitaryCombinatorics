import Formalizations.UniversalNull.BitMarkov

/-! An open vertical section over a new first coordinate. Only the packed test points are restricted to the old space Q. -/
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
set_predicate BoxDepth_d / boxDepth_m (w Q f g U x y n) in M :=
  ⟪∀ z ∈ Q, ∀ a b, bitRead_sat_l(w,f,z,a) → bitRead_sat_l(w,g,z,b) →
    CantorMass.agree_sat_l(n,x,a) → CantorMass.agree_sat_l(n,y,b) → z ∈ U⟫

set_predicate VerticalOpen_d / verticalOpen_m (w P Q f g U x O) in M :=
  ⟪∀ y, y ∈ O ↔ y ∈ P ∧ ∃ n ∈ w, BoxDepth_d(w,Q,f,g,U,x,y,n)⟫

set_predicate DepthBound_d / depthBound_m (n A x U g f Q w) bound in M :=
  ⟪∀ y ∈ A, boxDepth_sat_l(w,Q,f,g,U,x,y,n)⟫
end

theoremₛ depth_refine (b : BoxDepth_d M w Q f g U x y n) (nm : M.MemberSubset n m)
    (yv : Agree_d M n y v) : BoxDepth_d M w Q f g U x v m :=
  fun z hz a c ra rc sa sc => b z hz a c ra rc (trim nm sa) (link yv (trim nm sc))

theoremₛ vertical_open (vo : VerticalOpen_d M w P Q f g U x O) :
    CantorMass.Open_d M w P O := by
  refine ⟨fun _ h => ((vo _).mp h).1,?_⟩
  intro y hy
  obtain_dep ⟨_,n,hn,b⟩ := (vo y).mp hy
  exact ⟨n,hn,fun v hv yv => (vo v).mpr ⟨hv,n,hn,depth_refine b (fun _ h => h) yv⟩⟩

include Z in
theoremₛ vertical_exists (w P Q f g U x : M.Domain) :
    ∃ O, VerticalOpen_d M w P Q f g U x O := by
  obtainₛ O,cut := ⟪y ∈ P | ∃ n ∈ w, boxDepth_sat_l(w,Q,f,g,U,x,y,n)⟫
  exact ⟨O,cut⟩

include Z hw py in
theoremₛ uniform_depth (vo : VerticalOpen_d M w P Q f g U x O)
    (cc : Clopen_d M w P C) (co : M.MemberSubset C O) :
    ∃ m, M.mem m w ∧ DepthBound_d M m C x U g f Q w := by
  obtainₛ T,pt := ⟪𝒫(P)⟫
  obtainₛ I,cut := ⟪A ∈ T | ∃ n ∈ w, ∀ y, y ∈ A ↔ y ∈ P ∧ boxDepth_sat_l(w,Q,f,g,U,x,y,n)⟫
  have op A (ha : M.mem A I) : CantorMass.Open_d M w P A := by
    obtain_dep ⟨_,n,hn,read⟩ := (cut A).mp ha
    refine open_of_clopen ⟨fun _ h => ((read _).mp h).1,n,hn,?_⟩
    exact fun y hy v hv yv => (read v).mpr
      ⟨hv,depth_refine ((read y).mp hy).2 (fun _ h => h) yv⟩
  obtain_dep ⟨J,fj,ji,cover⟩ := compact_piece Z hw py cc op (by
    intro y hy
    obtain_dep ⟨hp,n,hn,b⟩ := (vo y).mp (co y hy)
    obtainₛ A,read := ⟪v ∈ P | boxDepth_sat_l(w,Q,f,g,U,x,v,n)⟫
    exact ⟨A,(cut A).mpr ⟨(pt A).mpr (fun v h => ((read v).mp h).1),n,hn,read⟩,
      (read y).mpr ⟨hp,b⟩⟩)
  let ρ := ((((((Definable.nilEnv w).push w).push Q).push f).push g).push U).push x
  let φ : BinarySchema 6 := {code := closedₛ[depthBound_m_freeClosed] depthBound_m}
  have spec A n : φ.denote ρ A n ↔ DepthBound_d M n A x U g f Q w :=
    readₛ depthBound_sat_l M Z.1 ((ρ.push A).push n)
  obtain_dep ⟨m,hm,bound⟩ := finite_threshold Z hw fj φ ρ (by
    intro A ha
    obtain_dep ⟨_,n,hn,read⟩ := (cut A).mp (ji A ha)
    exact ⟨n,hn,(spec A n).mpr (fun y hy => ((read y).mp hy).2)⟩)
  refine ⟨m,hm,?_⟩
  intro y hy
  obtain_dep ⟨A,ha,ya⟩ := cover y hy
  obtain_dep ⟨n,_,nm,ok⟩ := bound A ha
  exact depth_refine ((spec A n).mp ok y ya) (((hw.isOrdinal kp).mem hm).transitive.memberSubset nm)
    (agree_self n y)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
