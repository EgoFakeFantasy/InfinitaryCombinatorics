import Formalizations.UniversalNull.SampleChart
import Formalizations.UniversalNull.FiniteRequirements
import CantorBook
import CantorCompact

/-! The separating chain of initial clopens in the model's Cantor space.
No external enumeration of its finite words is used. -/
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
set_predicate Earlier_d / earlier_m (n x y) in M :=
  ⟪∃ i ∈ n, CantorMass.agree_sat_l(i,x,y) ∧ i ∉ x ∧ i ∈ y⟫
set_predicate Start_d / start_m (w P K) in M :=
  ⟪CantorMass.clopen_sat_l(w,P,K) ∧ ∀ x ∈ K, ∀ y ∈ P, y ∉ K → Earlier_d(w,x,y)⟫
set_predicate Cuts_d / cuts_m (w P C) in M :=
  ⟪∀ K, K ∈ C ↔ Start_d(w,P,K)⟫
end

include Z in
theoremₛ first_bit (hn : M.IsOrdinal n) (no : ¬ Agree_d M n x y) : Earlier_d M n x y ∨ Earlier_d M n y x := by
  obtainₛ D,cut := ⟪i ∈ n | ¬ (i ∈ x ↔ i ∈ y)⟫
  have pos : ∃ i, M.mem i D := by
    apply Classical.byContradiction
    intro bad
    exact no fun i hi => Classical.byContradiction fun h => bad ⟨i,(cut i).mpr ⟨hi,h⟩⟩
  obtain ⟨i,hit,least⟩ := KP.mem_minimal_exists_d kp pos
  obtain ⟨hi,diff⟩ := (cut i).mp hit
  have eq : Agree_d M i x y := by
    intro j ji
    exact Classical.byContradiction fun h => least j ((cut j).mpr ⟨hn.transitive i hi j ji,h⟩) ji
  by_cases ix : M.mem i x
  · exact .inr ⟨i,hi,flip eq,fun iy => diff ⟨fun _ => iy,fun _ => ix⟩,ix⟩
  exact .inl ⟨i,hi,eq,ix,Classical.byContradiction fun iy => diff
    ⟨fun h => (ix h).elim,fun h => (iy h).elim⟩⟩

include Z in
theoremₛ opposite (hn : M.IsOrdinal n) (h : Earlier_d M n x y) (g : Earlier_d M n y x) : False := by
  obtain ⟨i,hi,a,u,v⟩ := h
  obtain ⟨j,hj,b,p,q⟩ := g
  rcases hn.compare_eq_l Z.1 hi hj with rfl|ij|ji
  · exact u q
  · exact u ((b i ij).mp v)
  exact p ((a j ji).mp q)

include Z in
theoremₛ earlier_trans (hn : M.IsOrdinal n) (h : Earlier_d M n x y) (g : Earlier_d M n y z) :
    Earlier_d M n x z := by
  obtain ⟨i,hi,a,u,v⟩ := h
  obtain ⟨j,hj,b,p,q⟩ := g
  rcases hn.compare_eq_l Z.1 hi hj with rfl|ij|ji
  · exact (p v).elim
  · exact ⟨i,hi,link a (trim ((hn.mem hj).transitive.memberSubset ij) b),u,(b i ij).mp v⟩
  exact ⟨j,hj,link (trim ((hn.mem hi).transitive.memberSubset ji) a) b,
    fun e => p ((a j ji).mp e),q⟩

theoremₛ earlier_left (hn : M.IsOrdinal n) (a : Agree_d M n x y)
    (h : Earlier_d M n y z) : Earlier_d M n x z := by
  obtain ⟨i,hi,b,p,q⟩ := h
  exact ⟨i,hi,link (trim (hn.transitive.memberSubset hi) a) b,fun e => p ((a i hi).mp e),q⟩

theoremₛ earlier_right (hn : M.IsOrdinal n) (h : Earlier_d M n x y)
    (a : Agree_d M n y z) : Earlier_d M n x z := by
  obtain ⟨i,hi,b,p,q⟩ := h
  exact ⟨i,hi,link b (trim (hn.transitive.memberSubset hi) a),p,(a i hi).mp q⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
