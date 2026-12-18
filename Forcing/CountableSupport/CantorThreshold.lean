import CantorCost

/-! Synchronize the deciding and counting levels of an internally finite family. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace CantorMass
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf

theoremₛ finite_threshold (hw : M.IsOmega w) (fi : fin I) {l : Nat}
    (φ : BinarySchema l) (ρ : Env M l) (exists' : ∀ i, M.mem i I → ∃ n, M.mem n w ∧ φ.denote ρ i n) :
    ∃ m, M.mem m w ∧ ∀ i, M.mem i I → ∃ n, M.mem n w ∧ M.mem n m ∧ φ.denote ρ i n := by
  obtain_dep ⟨f,fn,good⟩ := ZFC.uniformize_formula_l pairs Z φ ρ exists'
  obtainₛ B,ran := ⟪ranₛ(f)⟫
  have sub : M.MemberSubset B w :=
    fun n h => ((ran n).mp h).elim fun _ e => fn.output_mem_of_pairMember e
  have map : M.IsSetFunctionFromTo pairs f I B := by
    refine ⟨fn.1,fn.2.1,?_⟩
    intro i hi
    obtain_dep ⟨n,_,e⟩ := fn.2.2 i hi
    exact ⟨n,(ran n).mpr ⟨i,e⟩,e⟩
  have small := ZF.finite_image_l pairs zf hw fi map (by
    intro n hn
    obtain_dep ⟨i,in'⟩ := (ran n).mp hn
    exact ⟨i,fn.input_mem_of_pairMember in',in'⟩)
  obtain_dep ⟨m,hm,bound⟩ := ZF.finite_nat_bound_l pairs zf hw small sub
  refine ⟨m,hm,?_⟩
  intro i hi
  obtain_dep ⟨n,hn,e⟩ := fn.2.2 i hi
  exact ⟨n,hn,bound n ((ran n).mpr ⟨i,e⟩),good i n e⟩

include Z in
theoremₛ decide_family (hw : M.IsOmega w) (fi : fin I)
    (cl : ∀ X, M.mem X I → Clopen_d M w P X) :
    ∃ m, M.mem m w ∧ ∀ X, M.mem X I → Decided_d M P X m := by
  let ρ := (Definable.nilEnv w).push P
  let φ : BinarySchema 1 := {
    code := closedₛ decided_m (.bound 2) (.bound 1) .newest }
  have rel X n : φ.denote ρ X n ↔ Decided_d M P X n :=
    readₛ decided_sat_l M ((ρ.push X).push n)
      (.bound 2) (.bound 1) .newest
  obtain_dep ⟨m,hm,bound⟩ := finite_threshold Z hw fi φ ρ (by
    intro X hx
    obtain_dep ⟨n,hn,dec⟩ := (cl X hx).2
    exact ⟨n,hn,(rel X n).mpr dec⟩)
  refine ⟨m,hm,?_⟩
  intro X hx
  obtain_dep ⟨n,_,nm,good⟩ := bound X hx
  exact later ((rel X n).mp good) (((hw.isOrdinal kp).mem hm).transitive.memberSubset nm)

include Z in
theoremₛ clopen_finite_union (hw : M.IsOmega w) (fi : fin I)
    (cl : ∀ X, M.mem X I → Clopen_d M w P X) (un : M.IsUnionOf U I) :
    Clopen_d M w P U := by
  obtain_dep ⟨m,hm,dec⟩ := decide_family Z hw fi cl
  refine ⟨?_,m,hm,?_⟩
  · intro x hx
    obtain_dep ⟨X,hX,e⟩ := (un x).mp hx
    exact (cl X hX).1 x e
  intro x hx y hy eq
  obtain_dep ⟨X,hX,e⟩ := (un x).mp hx
  exact (un y).mpr ⟨X,hX,dec X hX x e y hy eq⟩

variable (J : kpair_convention_l.Interpretation M) in
set_predicate After_d / after_m (w D X n) in M using J :=
  ⟪∀ m ∈ w, n ⊆ m → ∀ U A, Formula.satisfies_isPowerSet_iff(U,m) →
    words_sat_l(m,X,A) → upper_sat_l(D,A,U)⟫

theoremₛ cost_family (hw : M.IsOmega w) (fi : fin I)
    (small : ∀ X, M.mem X I → Cost_d pairs w D X) :
    ∃ m, M.mem m w ∧ ∀ X, M.mem X I → After_d pairs w D X m := by
  let ρ := ((Definable.nilEnv w).push w).push D
  let φ : BinarySchema 2 := {
    code := closedₛ after_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel X n : φ.denote ρ X n ↔ After_d pairs w D X n :=
    readₛ after_sat_l pairs Z.1 ((ρ.push X).push n)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨m,hm,bound⟩ := finite_threshold Z hw fi φ ρ (by
    intro X hx
    obtain_dep ⟨n,hn,cost⟩ := small X hx
    exact ⟨n,hn,(rel X n).mpr cost⟩)
  refine ⟨m,hm,?_⟩
  intro X hx l hl ml U A u a
  obtain_dep ⟨n,_,nm,good⟩ := bound X hx
  exact (rel X n).mp good l hl (fun i h =>
    ml i (((hw.isOrdinal kp).mem hm).transitive n nm i h)) U A u a

end CantorMass
end InfinitaryCombinatorics.CountableSupport
