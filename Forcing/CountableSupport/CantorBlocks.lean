import CantorPatch

/-! Finite block decompositions of a cylinder and its refinements. -/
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

variable (M : Structure.{u}) in
set_predicate Describes_d / describes_m (D z v) in M :=
  ⟪∃ t x, kpair_sat_l(v,t,x) ∧ patch_sat_l(D,t,x,z)⟫

theoremₛ restore_bits (ab : prod W A B)
    (read : ∀ z, M.mem z C → ∃ t x, M.mem t A ∧ M.mem x B ∧ Patch_d M D t x z) :
    card C W := by
  let ρ := (Definable.nilEnv D).push D
  let φ : BinarySchema 1 := {
    code := closedₛ describes_m (.bound 2) (.bound 1) .newest }
  have rel z v : φ.denote ρ z v ↔ Describes_d M D z v :=
    readₛ describes_sat_l M Z.1 ((ρ.push z).push v)
      (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := C) (Y := W) (by
    intro z hz
    obtain_dep ⟨t,x,ht,hx,p⟩ := read z hz
    obtain_dep ⟨v,tx⟩ := (pairs).total t x
    exact ⟨v,(ab v).mpr ⟨t,ht,x,hx,tx⟩,(rel z v).mpr ⟨t,x,tx,p⟩⟩)
  refine ⟨f,fn,?_⟩
  intro y z v yv zv
  obtain_dep ⟨t,x,tx,p⟩ := (rel y v).mp (law y v yv)
  obtain_dep ⟨s,a,sa,q⟩ := (rel z v).mp (law z v zv)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tx sa
  exact patch_unique Z p q

include Z in
theoremₛ decompose (D z : M.Domain) :
    ∃ t x, M.MemberSubset t D ∧ M.MemberSubset x z ∧
      (∀ i, M.mem i x ↔ M.mem i z ∧ ¬ M.mem i D) ∧ Patch_d M D t x z := by
  obtainₛ t,cut := ⟪i ∈ D | i ∈ z⟫
  obtainₛ x,rest := ⟪i ∈ z | i ∉ D⟫
  refine ⟨t,x,fun i hi => ((cut i).mp hi).1,fun i hi => ((rest i).mp hi).1,rest,?_⟩
  intro i
  constructor
  · intro hi
    by_cases d : M.mem i D
    · exact .inl ((cut i).mpr ⟨d,hi⟩)
    exact .inr ⟨(rest i).mpr ⟨hi,d⟩,d⟩
  exact fun h => h.elim (fun e => ((cut i).mp e).2) (fun e => ((rest i).mp e.1).1)

/-- For a clopen decided at n, passing to any later m has the same
multiplicative cost as for the entire cube. -/
theoremₛ free_bits (power : pow P w) (mw : M.MemberSubset m w) (nm : M.MemberSubset n m)
    (gap : ∀ i, M.mem i D ↔ M.mem i m ∧ ¬ M.mem i n)
    (dec : Decided_d M P X n) (a : Words_d M n X A) (b : Words_d M m X B)
    (slots : pow S D) (sa : prod W S A) : card W B ∧ card B W := by
  have off {i} (hi : M.mem i n) : ¬ M.mem i D := fun e => ((gap i).mp e).2 hi
  constructor
  · refine reset_bits Z sa (fun t ht => (slots t).mp ht) ?_ ?_
    · intro x y hx hy i hi
      have out := ((gap i).mp hi).2
      exact ⟨fun h => (out (((a x).mp hx).2 i h)).elim,
        fun h => (out (((a y).mp hy).2 i h)).elim⟩
    intro t x z ht hx patch
    have sub := (slots t).mp ht
    obtain ⟨xx,xn⟩ := (a x).mp hx
    have zm := patch_sub patch (fun i hi => ((gap i).mp (sub i hi)).1)
      (fun i hi => nm i (xn i hi))
    exact (b z).mpr ⟨dec x xx z ((power z).mpr (fun i hi => mw i (zm i hi)))
      (fun _ hi => patch_off patch sub (off hi)),zm⟩
  apply restore_bits Z sa (D := D)
  intro z hz
  obtain ⟨zx,zm⟩ := (b z).mp hz
  obtain_dep ⟨t,x,td,xz,rest,p⟩ := decompose Z D z
  have xn : M.MemberSubset x n := by
    intro i hi
    apply Classical.byContradiction
    exact fun no => ((rest i).mp hi).2 ((gap i).mpr ⟨zm i (xz i hi),no⟩)
  have xx := dec z zx x ((power x).mpr (fun i h => mw i (zm i (xz i h))))
    (flip (fun _ hi => patch_off p td (off hi)))
  exact ⟨t,x,(slots t).mpr td,(a x).mpr ⟨xx,xn⟩,p⟩

end CantorMass
end InfinitaryCombinatorics.CountableSupport
