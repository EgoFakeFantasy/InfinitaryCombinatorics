import NiceNames

/-! Antichain decisions on every point of a small set. -/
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
section
variable (M : Structure.{u})

set_predicate Decisions_d / decisions_m (b D V t i A) in M :=
  ⟪antichain_sat_l(D,V,D,A) ∧
    (∀ p ∈ A, named_mem_sat_l(D,V,D,b,t,i,p)) ∧
    ∀ p ∈ D, named_mem_sat_l(D,V,D,b,t,i,p) → ∃ q ∈ A, cmp_sat_l(D,V,D,p,q)⟫

set_predicate Table_d / table_m (b D V N t F) in M :=
  ⟪(∀ i ∈ N, ∃ A, entry_sat_l(i,A,F)) ∧
    ∀ i A, entry_sat_l(i,A,F) → i ∈ N ∧ Decisions_d(b,D,V,t,i,A)⟫
end

include Z in
theoremₛ decisions (O : order D V D) (b t i : M.Domain) :
    ∃ A, Decisions_d M b D V t i A := by
  obtainₛ T,cut := ⟪p ∈ D | named_mem_sat_l(D,V,D,b,t,i,p)⟫
  obtain_dep ⟨A,sub,ant,maximal⟩ := antichain_subset_l Z O T
  exact ⟨A,ant,fun p hp => ((cut p).mp (sub p hp)).2,
    fun p hp h => maximal p ((cut p).mpr ⟨hp,h⟩) hp (nz Z hp)⟩

/-- Choose an antichain for each input and take their union.
The uniform bound on antichains need not be regular. -/
theoremₛ table (hw : M.IsOmega w) (O : order D V D) (inf : M.IsInfiniteCardinal pairs w ν)
    (cc : Ccc_d M pairs ν D V D) (size : card N ν) (b t : M.Domain) :
    ∃ F S, Table_d M b D V N t F ∧ M.MemberSubset S D ∧ card S ν ∧
      ∀ i A, ent i A F → M.MemberSubset A S := by
  let ρ := ((((Definable.nilEnv b).push b).push D).push V).push t
  let φ : BinarySchema 4 := {
    code := closedₛ decisions_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i A : φ.denote ρ i A ↔ Decisions_d M b D V t i A :=
    readₛ decisions_sat_l M Z.1 ((ρ.push i).push A)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨_,F,fn,law⟩ := ZFC.collect_choice_l pairs Z φ ρ N (by
    intro i _
    obtain_dep ⟨A,h⟩ := decisions Z O b t i
    exact ⟨A,(rel i A).mpr h⟩)
  have data i A (ia : ent i A F) := (rel i A).mp (law i A ia)
  obtainₛ H,ran := ⟪ranₛ(F)⟫
  obtainₛ S,un := ⟪⋃H⟫
  refine ⟨F,S,⟨fun i hi => (fn.2.1 i).mp hi,
    fun i A ia => ⟨fn.input_mem_of_pairMember ia,data i A ia⟩⟩,?_,?_,
    fun i A ia p hp => (un p).mpr ⟨A,(ran A).mpr ⟨i,ia⟩,hp⟩⟩
  · intro p hp
    obtain_dep ⟨A,ha,pa⟩ := (un p).mp hp
    obtain_dep ⟨i,ia⟩ := (ran A).mp ha
    exact ((data i A ia).1.1 p pa).1
  apply ZFC.infinite_union_l pairs Z hw inf (small_range Z inf.1.1 size fn.1 fn.2.1 ran) un
  intro A ha
  obtain_dep ⟨i,ia⟩ := (ran A).mp ha
  exact cc A (data i A ia).1

end Submatrix
end InfinitaryCombinatorics.CountableSupport
