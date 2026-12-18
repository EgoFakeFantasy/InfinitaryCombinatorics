import HullIndex

/-! Reflect all solvable upper-bound requests for a set of orders. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Submatrix
open Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
variable (I : kpair_convention_l.Interpretation M) in
set_predicate Requests_d / requests_m (θ J A K) in M using I :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(K,θ) ∧ Reserve_d(J,A,K)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Reflects_d / reflects_m (μ J H) in M using I :=
  ⟪∀ D E, entry_sat_l(D,E,J) → ∀ A, A ⊆ D → A ⊆ H →
    Formula.satisfies_cardinalLessOrEqual_iff(A,μ) →
    (∃ y, High_d(D,E,A,y)) → ∃ y ∈ H, High_d(D,E,A,y)⟫

include Z in
theoremₛ ambient (J : M.Domain) :
    ∃ P, ∀ D E, ent D E J → ∀ A, M.MemberSubset A D → M.mem A P := by
  obtainₛ U,h := ⟪⋃J⟫
  obtainₛ W,k := ⟪⋃U⟫
  obtainₛ B,un := ⟪⋃W⟫
  obtainₛ P,pow := ⟪𝒫(B)⟫
  refine ⟨P,?_⟩
  rintro D E ⟨z,tag,hz⟩ A sub
  obtain_dep ⟨v,vz,dv⟩ := (kpair_union_l M tag D).mpr (.inl rfl)
  have dw := (k D).mpr ⟨v,(h v).mpr ⟨z,hz,vz⟩,dv⟩
  exact (pow A).mpr fun x hx => (un x).mpr ⟨D,dw,sub x hx⟩

/-- One operation for all the orders in J. Its output bound
is θ and it can be used at any input size μ. -/
theoremₛ reflection_rule (big : M.IsCardinal pairs θ) (size : card J θ) :
    ∃ G, Rule_d pairs θ G ∧
      ∀ μ H, Stable_d pairs μ G H → Reflects_d pairs μ J H := by
  obtain_dep ⟨P,p⟩ := ambient Z J
  let ρ := ((Definable.nilEnv θ).push θ).push J
  let φ : BinarySchema 2 := {
    code := closedₛ requests_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel A K : φ.denote ρ A K ↔ Requests_d pairs θ J A K :=
    readₛ requests_sat_l pairs Z.1 ((ρ.push A).push K)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨_,f,fn,pick⟩ := ZFC.collect_choice_l pairs Z φ ρ P (by
    intro A _
    obtain_dep ⟨K,h⟩ := reserve Z big size A
    exact ⟨K,(rel A K).mpr h⟩)
  obtainₛ R,ran := ⟪ranₛ(f)⟫
  obtainₛ U,un := ⟪⋃R⟫
  obtainₛ W,both := ⟪P ∪ U⟫
  obtainₛ G,_rel,law := ⟪A, y ∈ W | ∃ K, entry_sat_l(A,K,f) ∧ y ∈ K⟫ using pairs
  refine ⟨G,?_,?_⟩
  · intro A _
    by_cases h : M.mem A P
    · obtain_dep ⟨K,_,ak⟩ := fn.2.2 A h
      refine ⟨K,((rel A K).mp (pick A K ak)).1,fun y ay => ?_⟩
      obtain_dep ⟨_,_,L,al,yl⟩ := (law A y).mp ay
      exact fn.1.2 A L K al ak ▸ yl
    refine ⟨θ,reflexive_size Z θ,fun y ay => ?_⟩
    obtain_dep ⟨_,_,K,ak,_⟩ := (law A y).mp ay
    exact (h (fn.input_mem_of_pairMember ak)).elim
  intro μ H st D E de A ad ah sm ex
  have ap := p D E de A ad
  obtain_dep ⟨K,_,ak⟩ := fn.2.2 A ap
  obtain_dep ⟨y,yk,high⟩ := ((rel A K).mp (pick A K ak)).2 D E de ex
  have yu := (un y).mpr ⟨K,(ran K).mpr ⟨A,ak⟩,yk⟩
  exact ⟨y,st A ah sm y ((law A y).mpr ⟨(both A).mpr (.inl ap),
    (both y).mpr (.inr yu),K,ak,yk⟩),high⟩

end Submatrix
end InfinitaryCombinatorics.CountableSupport
