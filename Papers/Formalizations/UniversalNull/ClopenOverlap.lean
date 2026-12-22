import Formalizations.UniversalNull.CoreMeasure

/-! A positive intersection can be secured with independent clopen approximations. The two levels of slack pay for the two approximation errors and a hypothetical null intersection. -/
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
variable {Φ Ψ Λ Ξ Δ Θ Φ₁ Ψ₁ Λ₁ Δ₁ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate CloseClopen_d / closeClopen_m (w P k X A) in M using I₀ :=
  ⟪clopen_sat_l(w,P,A) ∧ ∃ U, CantorMass.error_sat_l(w,P,k,U) ∧ CantorMass.outside_sat_l(U,X,A)⟫

set_predicate OverlapGap_d / overlapGap_m (w P k A B) in M using I₀ :=
  ⟪∃ i j H, i ∈ j ∧ j ∈ k ∧ (∀ x, x ∈ H ↔ x ∈ A ∧ x ∈ B) ∧
    ¬ CantorMass.tiny_sat_l(w,i,H)⟫
end

include hw py in
theoremₛ gap_for_intersection (cut : ∀ x, M.mem x H ↔ M.mem x X ∧ M.mem x Y)
    (sub : M.MemberSubset H P) (pos : ¬ Null_d pairs w P H) :
    ∃ k, M.mem k w ∧ ∀ A B, CloseClopen_d pairs w P k X A → CloseClopen_d pairs w P k Y B →
      OverlapGap_d pairs w P k A B := by
  apply Classical.byContradiction
  intro fail
  apply pos
  refine ⟨sub,?_⟩
  intro n hn
  obtain_dep ⟨i,si,hi⟩ := hw.1.2 n hn
  obtain_dep ⟨j,sj,hj⟩ := hw.1.2 i hi
  obtain_dep ⟨k,sk,hk⟩ := hw.1.2 j hj
  apply Classical.byContradiction
  intro none
  refine fail ⟨k,hk,?_⟩
  rintro A B ⟨ca,U,eu,out⟩ ⟨cb,V,ev,off⟩
  obtainₛ T,read := ⟪x ∈ A | x ∈ B⟫
  refine ⟨i,j,T,sj.predecessor_mem,sk.predecessor_mem,read,?_⟩
  intro tiny
  have err : Error_d pairs w P i T :=
    ⟨open_of_clopen (clopen_inter Z hw ca cb read),light Z P tiny⟩
  obtain_dep ⟨O,eo,cover⟩ := error_add Z hw py hk sk.predecessor_mem eu ev
  obtain_dep ⟨D,ed,total⟩ := error_add Z hw py hi si.predecessor_mem err
    (error_weaken Z eo (((hw.isOrdinal kp).mem hj).transitive.memberSubset sj.predecessor_mem))
  refine none ⟨D,ed.1,ed.2,?_⟩
  intro x h
  apply (total x).mpr
  by_cases hit : M.mem x O
  · exact .inr hit
  have miss := mt (cover x).mpr hit
  exact .inl ((read x).mpr ⟨(out x (fun t => miss (.inl t))).mp ((cut x).mp h).1,
    (off x (fun t => miss (.inr t))).mp ((cut x).mp h).2⟩)

include hw py in
theoremₛ overlap_of_gap (hk : M.mem k w) (xa : CloseClopen_d pairs w P k X A)
    (yb : CloseClopen_d pairs w P k Y B) (gap : OverlapGap_d pairs w P k A B)
    (cut : ∀ x, M.mem x H ↔ M.mem x X ∧ M.mem x Y) : ¬ Null_d pairs w P H := by
  rintro nul
  obtain_dep ⟨ca,U,eu,out⟩ := xa
  obtain_dep ⟨cb,V,ev,off⟩ := yb
  obtain_dep ⟨i,j,T,ij,jk,read,large⟩ := gap
  have hj := (hw.isOrdinal kp).transitive _ hk _ jk
  obtain_dep ⟨O,eo,cover⟩ := error_add Z hw py hk jk eu ev
  obtain_dep ⟨D,op,small,sub⟩ := nul.2 j hj
  obtain_dep ⟨F,ef,all⟩ := error_add Z hw py hj ij eo ⟨op,small⟩
  refine large (ef.2 T (clopen_inter Z hw ca cb read) ?_)
  intro x h
  apply (all x).mpr
  by_cases hit : M.mem x O
  · exact .inl hit
  have miss := mt (cover x).mpr hit
  exact .inr (sub x ((cut x).mpr ⟨(out x (fun t => miss (.inl t))).mpr ((read x).mp h).1,
    (off x (fun t => miss (.inr t))).mpr ((read x).mp h).2⟩))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
