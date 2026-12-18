import CantorNull

/-! Compact truncation for geometric tails of small open sets. -/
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

variable (M : Structure.{u}) in
set_predicate Early_d / early_m (P F k b x) in M :=
  ⟪∃ i ∈ b, i ∉ k ∧ ∃ U, entry_sat_l(i,U,F) ∧ inside_sat_l(P,U,b,x)⟫

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Excess_d / excess_m (w P F b k) in M using J :=
  ⟪∃ C, clopen_sat_l(w,P,C) ∧ ¬ tiny_sat_l(w,k,C) ∧
    ∀ x ∈ C, early_sat_l(P,F,k,b,x)⟫

include Z in
/-- A compact part of the union sees boundedly many rows,
each of which can be truncated to a clopen layer at the same bound. -/
theoremₛ cut_tail (hw : M.IsOmega w) (power : pow P w) (cl : Clopen_d M w P C)
    (cover : ∀ x, M.mem x C → ∃ i, M.mem i w ∧ ¬ M.mem i k ∧ ∃ U,
      ent i U F ∧ Open_d M w P U ∧ M.mem x U) :
    ∃ b, M.mem b w ∧ ∀ x, M.mem x C → Early_d M P F k b x := by
  let ρ := (((Definable.nilEnv w).push P).push F).push k
  let φ : BinarySchema 3 := {
    code := closedₛ early_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel n x : φ.denote ρ n x ↔ Early_d M P F k n x :=
    readₛ early_sat_l M Z.1 ((ρ.push n).push x)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  have ord := hw.isOrdinal kp
  obtain_dep ⟨b,hb,all⟩ := sweep_formula Z hw power cl φ ρ (by
    intro x hx
    obtain_dep ⟨i,hi,ik,U,iu,op,xu⟩ := cover x hx
    obtain_dep ⟨m,hm,near⟩ := op.2 x xu
    obtain_dep ⟨j,ij,hj⟩ := hw.1.2 i hi
    obtain_dep ⟨n,hn,jn,mn⟩ := join_nat Z hw hj hm
    refine ⟨n,hn,m,hm,fun y _ xy => (rel n y).mpr ⟨i,jn i ij.predecessor_mem,ik,U,iu,?_⟩⟩
    exact fun z hz yz => near z hz (link xy (trim mn yz)))
  refine ⟨b,hb,?_⟩
  intro x hx
  obtain_dep ⟨n,nb,e⟩ := all x hx
  obtain_dep ⟨i,hi,ik,U,iu,h⟩ := (rel n x).mp e
  have sub := (ord.mem hb).transitive.memberSubset nb
  exact ⟨i,sub i hi,ik,U,iu,fun y hy eq => h y hy (trim sub eq)⟩

/-- A violation of the geometric tail estimate would survive the
removal of its first row. Subtract a clopen layer of that row so the
remainder stays clopen. -/
theoremₛ shift_excess (hw : M.IsOmega w) (hb : M.mem b w)
    (s : M.SuccessorOf l k) (hl : M.mem l w)
    (unique : ∀ X Y, ent k X F → ent k Y F → X = Y)
    (cheap : ∀ U, ent k U F → Light_d pairs w P l U)
    (h : Excess_d pairs w P F b k) : Excess_d pairs w P F b l := by
  obtain_dep ⟨C,cl,big,cover⟩ := h
  by_cases hit : ∃ U, ent k U F
  case neg =>
    refine ⟨C,cl,fun tiny => big (soften Z tiny (fun i e => (s i).mpr (.inl e)) (fun _ e => e)),?_⟩
    intro x hx
    obtain_dep ⟨i,hi,ik,U,iu,near⟩ := cover x hx
    refine ⟨i,hi,?_,U,iu,near⟩
    intro e
    rcases (s i).mp e with lt | eq
    · exact ik lt
    exact hit ⟨U,Z.1.eq_of_same_members i k eq ▸ iu⟩
  obtain_dep ⟨U,ku⟩ := hit
  obtain_dep ⟨V,v⟩ := layer Z P U b
  obtainₛ R,diff := ⟪x ∈ C | x ∉ V⟫
  have cv := clopen_layer hb v
  refine ⟨R,clopen_diff Z hw cl cv diff,?_,?_⟩
  · intro tiny
    apply big
    apply pair_cost Z hw hl s.predecessor_mem (cheap U ku V cv (layer_sub v)) tiny
    intro x hx
    by_cases xv : M.mem x V
    · exact .inl xv
    exact .inr ((diff x).mpr ⟨hx,xv⟩)
  intro x hx
  obtain ⟨xc,out⟩ := (diff x).mp hx
  obtain_dep ⟨i,hi,ik,Y,iy,near⟩ := cover x xc
  refine ⟨i,hi,?_,Y,iy,near⟩
  intro e
  rcases (s i).mp e with lt | eq
  · exact ik lt
  have same := unique Y U (Z.1.eq_of_same_members i k eq ▸ iy) ku
  subst Y
  exact out ((v x).mpr ⟨cl.1 x xc,near⟩)

end CantorMass
end InfinitaryCombinatorics.CountableSupport
