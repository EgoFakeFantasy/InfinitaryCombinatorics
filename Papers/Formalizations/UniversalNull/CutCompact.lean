import Formalizations.UniversalNull.LexIntervals

/-! An internal finite set of forbidden clopens leaves an interval between a rejected cut and an accepted cut. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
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
variable (hw : M.IsOmega w) (py : pow P w)

section
variable (M : Structure.{u})
set_predicate Omitted_d / omitted_m (P C J I) in M :=
  ⟪∀ X, X ∈ I ↔ (X ∈ C ∧ X ∉ J) ∨ ∃ K ∈ C, K ∈ J ∧ ∀ x, x ∈ X ↔ x ∈ P ∧ x ∉ K⟫
set_predicate Remaining_d / remaining_m (C J F) in M :=
  ⟪∃ A ∈ C, A ∉ J ∧ ∃ B ∈ C, B ∈ J ∧ ∀ x ∈ B, x ∉ A → ∀ X ∈ F, x ∉ X⟫
end

variable (cc : Cuts_d M w P C) (high : M.mem P J)
    (low : ∀ K, (∀ x, ¬ M.mem x K) → ¬ M.mem K J)
    (up : ∀ A B, M.mem A C → M.mem B C → M.MemberSubset A B → M.mem A J → M.mem B J)

include hw cc in
theoremₛ full_cut : M.mem P C :=
  (cc P).mpr ⟨full hw P,fun _ _ _ h n => (n h).elim⟩

include hw cc high low in
theoremₛ survives (cut : Omitted_d M P C J I) (fin : Finite_d pairs w F)
    (sub : M.MemberSubset F I) : Remaining_d M C J F := by
  obtainₛ T,power := ⟪𝒫(F)⟫
  obtainₛ H,spec := ⟪G ∈ T | remaining_sat_l(C,J,G)⟫
  apply Forest.finite_requirements Z hw fin power (good := Remaining_d M C J) spec
  · intro G emp
    obtain ⟨o,e,ho⟩ := hw.1.1
    have c : M.mem o C := (cc _).mpr
      ⟨⟨fun x h => (e x h).elim,o,ho,fun x h => (e x h).elim⟩,fun x h => (e x h).elim⟩
    exact ⟨o,c,low _ e,P,full_cut hw cc,high,fun _ _ _ X h => (emp X h).elim⟩
  rintro G X L _ xf ⟨A,ac,no,B,bc,yes,prev⟩ ins
  rcases (cut X).mp (sub X xf) with ⟨xc,nx⟩ | ⟨K,kc,kj,comp⟩
  · have upper : ∃ U, M.mem U C ∧ ¬ M.mem U J ∧ M.MemberSubset A U ∧ M.MemberSubset X U := by
      rcases chain Z hw ((cc _).mp ac) ((cc _).mp xc) with h|h
      · exact ⟨X,xc,nx,h,fun _ e => e⟩
      exact ⟨A,ac,no,fun _ e => e,h⟩
    obtain ⟨U,uc,nu,au,xu⟩ := upper
    refine ⟨U,uc,nu,B,bc,yes,?_⟩
    intro x xb out Y yl
    rcases (ins _).mp yl with yg|rfl
    · exact prev x xb (fun h => out (au _ h)) Y yg
    exact fun h => out (xu _ h)
  have lower : ∃ U, M.mem U C ∧ M.mem U J ∧ M.MemberSubset U B ∧ M.MemberSubset U K := by
    rcases chain Z hw ((cc _).mp bc) ((cc _).mp kc) with h|h
    · exact ⟨B,bc,yes,fun _ e => e,h⟩
    exact ⟨K,kc,kj,h,fun _ e => e⟩
  obtain ⟨U,uc,uj,ub,uk⟩ := lower
  refine ⟨A,ac,no,U,uc,uj,?_⟩
  intro x xu out Y yl
  rcases (ins _).mp yl with yg|rfl
  · exact prev x (ub _ xu) out Y yg
  exact fun h => ((comp x).mp h).2 (uk _ xu)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
