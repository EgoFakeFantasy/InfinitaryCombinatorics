import CantorAlgebra

/-! Countable intersections, including the empty family, and the cores of a liminf. -/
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
local_alias "ent" => Entry_d M

theoremₛ meas_intersection (hw : M.IsOmega w) (py : pow P w)
    (count : card I w) (meas : ∀ X, M.mem X I → Meas_d pairs w P X)
    (inter : ∀ x, M.mem x A ↔ M.mem x P ∧ ∀ X, M.mem X I → M.mem x X) :
    Meas_d pairs w P A := by
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  obtainₛ f,fn,read := ⟪X ∈ I ↦ Y ∈ Q | ∀ x, x ∈ Y ↔ x ∈ P ∧ x ∉ X⟫ using pairs
  case total =>
    intro X _
    obtainₛ Y,cut := ⟪x ∈ P | x ∉ X⟫
    exact ⟨Y,cut⟩
  case unique => exact fun _ _ V W v u => Z.1.eq_of_same_members V W fun x => (v x).trans (u x).symm
  case bound => exact fun _ Y _ h => (pq Y).mpr fun x xy => ((h x).mp xy).1
  obtainₛ L,ran := ⟪ranₛ(f)⟫
  obtainₛ U,un := ⟪⋃L⟫
  have all := meas_open Z hw py (open_of_clopen (full hw P))
  have m : Meas_d pairs w P U := by
    apply meas_union Z hw py (small_range Z (hw.isOrdinal kp) count fn.1 fn.2.1 ran) _ un
    intro Y hy
    obtain_dep ⟨X,xy⟩ := (ran Y).mp hy
    obtain ⟨hx,h⟩ := (read X Y).mp xy
    exact meas_diff Z hw py all (meas X hx) h
  apply meas_diff Z hw py all m
  intro x
  refine (inter x).trans (and_congr_right fun xp => ?_)
  constructor
  · intro h e
    obtain_dep ⟨Y,hy,y⟩ := (un x).mp e
    obtain_dep ⟨X,xy⟩ := (ran Y).mp hy
    obtain ⟨hx,t⟩ := (read X Y).mp xy
    exact ((t x).mp y).2 (h X hx)
  intro no X hx
  obtain_dep ⟨Y,_,xy⟩ := fn.2.2 X hx
  exact Classical.byContradiction fun h => no ((un x).mpr
    ⟨Y,(ran Y).mpr ⟨X,xy⟩,(((read X Y).mp xy).2 x).mpr ⟨xp,h⟩⟩)

section
variable (M : Structure.{u})

set_predicate Stable_d / stable_m (w F n x) in M :=
  ⟪∀ j ∈ w, n ∈ j → ∀ X, entry_sat_l(j,X,F) → x ∈ X⟫

set_predicate Core_d / core_m (w P F C n) in M :=
  ⟪∀ x, x ∈ C ↔ x ∈ P ∧ Stable_d(w,F,n,x)⟫

set_predicate Liminf_d / liminf_m (w P F A) in M :=
  ⟪∀ x, x ∈ A ↔ x ∈ P ∧ ∃ n ∈ w, Stable_d(w,F,n,x)⟫

end

theoremₛ core_meas (hw : M.IsOmega w) (py : pow P w)
    (count : card I w) (range : ∀ i X, M.mem i w → ent i X F → M.mem X I)
    (meas : ∀ X, M.mem X I → Meas_d pairs w P X) (h : Core_d M w P F C n) :
    Meas_d pairs w P C := by
  obtainₛ J,cut := ⟪X ∈ I | ∃ j ∈ w, n ∈ j ∧ entry_sat_l(j,X,F)⟫
  have sub : M.MemberSubset J I := fun X e => ((cut X).mp e).1
  apply meas_intersection Z hw py (trans Z (inc Z sub) count) (fun X e => meas X (sub X e))
  intro x
  refine (h x).trans (and_congr_right fun _ => ?_)
  constructor
  · intro ok X hx
    obtain_dep ⟨_,j,hj,nj,y⟩ := (cut X).mp hx
    exact ok j hj nj X y
  exact fun ok j hj nj X y => ok X ((cut X).mpr ⟨range j X hj y,j,hj,nj,y⟩)

end CantorMass
end InfinitaryCombinatorics.CountableSupport
