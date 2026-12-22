import Formalizations.UniversalNull.FairProbability
import Formalizations.UniversalNull.DiagonalOldClopen
import Formalizations.UniversalNull.RandomForcedTrace

/-! Canonical interpretation of a ground measurable event: take the
union of the closed sets coded by its ground compact subsets. The order
and real-value comparisons below use only clopen approximation. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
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
open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open Mesh Birth
open Samples.Disintegration
open YesMetaZFC.SetTheory.Internal

section
variable (M : Structure.{u})
set_predicate ClosedBook_d / closedBook_m (w P K) in M :=
  ⟪∀ T, T ∈ K ↔ CantorMass.closed_sat_l(w,P,T)⟫

set_predicate Cores_d / cores_m (w P K X A) in M :=
  ⟪∀ x, x ∈ A ↔ x ∈ P ∧ ∃ T ∈ K, T ⊆ X ∧ inTree_sat_l(w,T,x)⟫

set_predicate Reopen_d / reopen_m (w P Q U O) in M :=
  ⟪∀ x, x ∈ O ↔ x ∈ P ∧ ∃ n ∈ w, CantorMass.inside_sat_l(Q,U,n,x)⟫
end

include Z in
theoremₛ closed_book (w P : M.Domain) : ∃ K, ClosedBook_d M w P K := by
  obtainₛ K,cut := ⟪T ∈ 𝒫(P) | CantorMass.closed_sat_l(w,P,T)⟫
  exact ⟨K,fun T => (cut T).trans ⟨And.right,fun h => ⟨h.1,h⟩⟩⟩

include Z in
theoremₛ cores (w P K X : M.Domain) : ∃ A, Cores_d M w P K X A := by
  obtainₛ A,cut := ⟪x ∈ P | ∃ T ∈ K, T ⊆ X ∧ inTree_sat_l(w,T,x)⟫
  exact ⟨A,cut⟩

include Z in
theoremₛ reopen (w P Q U : M.Domain) : ∃ O, Reopen_d M w P Q U O ∧ Open_d M w P O := by
  obtainₛ O,cut := ⟪x ∈ P | ∃ n ∈ w, CantorMass.inside_sat_l(Q,U,n,x)⟫
  refine ⟨O,cut,fun _ h => ((cut _).mp h).1,?_⟩
  intro x xo
  obtain ⟨_,n,hn,inside⟩ := (cut x).mp xo
  exact ⟨n,hn,fun y yp xy => (cut y).mpr ⟨yp,n,hn,fun t tq yt => inside t tq (link xy yt)⟩⟩

include Z in
theoremₛ compact_apart (hw : M.IsOmega w) (py : pow P w)
    (a : Closed_d M w P A) (b : Closed_d M w P B)
    (dis : ∀ x, M.mem x A → ¬ M.mem x B) : Apart_d M w A B := by
  obtainₛ U,ua := ⟪x ∈ P | x ∉ A⟫
  obtainₛ V,vb := ⟪x ∈ P | x ∉ B⟫
  obtainₛ R,graph,rel := ⟪n,x ∈ P | CantorMass.either_sat_l(P,U,V,n,x)⟫ using pairs
  have nw {n} (hn : M.mem n w) := (py n).mpr ((hw.isOrdinal kp).transitive.memberSubset hn)
  obtain ⟨m,hm,bound⟩ := sweep Z hw py (CantorMass.full hw P) (H := R) (by
    intro x hx
    by_cases ax : M.mem x A
    · obtain ⟨n,hn,h⟩ := (closed_complement b vb).2 _ ((vb x).mpr ⟨hx,dis x ax⟩)
      exact ⟨n,hn,n,hn,fun y hy xy => (rel _ _).mpr
        ⟨nw hn,hy,.inr (fun t ht yt => h t ht (link xy yt))⟩⟩
    obtain ⟨n,hn,h⟩ := (closed_complement a ua).2 _ ((ua x).mpr ⟨hx,ax⟩)
    exact ⟨n,hn,n,hn,fun y hy xy => (rel _ _).mpr
      ⟨nw hn,hy,.inl (fun t ht yt => h t ht (link xy yt))⟩⟩)
  refine ⟨m,hm,?_⟩
  intro x hx y hy xy
  obtain ⟨n,hn,nx⟩ := bound x (a.1 _ hx)
  rcases ((rel n x).mp nx).2.2 with h|h
  · exact ((ua x).mp (h x (a.1 _ hx) (agree_self _ _))).2 hx
  exact ((vb y).mp (h y (b.1 _ hy) (trim (((hw.isOrdinal kp).mem hm).transitive.memberSubset hn) xy))).2 hy

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
