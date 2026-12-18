import CantorTarget

/-! Internal nested intersections relative to a closed positive set. -/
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

include Z in
theoremₛ nested (hw : M.IsOmega w) (fn : M.IsSetFunctionFromTo pairs H w Q)
    (step : ∀ i j A B, M.SuccessorOf j i → ent i A H → ent j B H → M.MemberSubset B A) :
    ∀ n, M.mem n w → ∀ B, ent n B H → ∀ i, M.mem i n → ∀ A, ent i A H → M.MemberSubset B A := by
  apply hw.induction (fun n => ∀ B, ent n B H →
    ∀ i, M.mem i n → ∀ A, ent i A H → M.MemberSubset B A)
  · obtainₛ T,cut := ⟪n ∈ w | ∀ B, entry_sat_l(n,B,H) →
      ∀ i ∈ n, ∀ A, entry_sat_l(i,A,H) → B ⊆ A⟫
    exact ⟨T,cut⟩
  · exact fun _ empty _ _ i hi => (empty i hi).elim
  intro n hn ih m s B mb i hi A ia
  obtain_dep ⟨C,_,nc⟩ := fn.2.2 n hn
  have bc := step n m C B s nc mb
  rcases (s i).mp hi with lt | eq
  · exact fun x hx => ih C nc i lt A ia x (bc x hx)
  have e := Z.1.eq_of_same_members i n eq
  subst i
  exact fn.1.2 n C A nc ia ▸ bc

variable (M : Structure.{u}) in
set_predicate Gone_d / gone_m (U H n x) in M :=
  ⟪x ∈ U ∨ ∃ C, entry_sat_l(n,C,H) ∧ x ∉ C⟫

/-- Internal nested intersection outside an open set. If every
point is lost, compactness bounds all required loss indices. -/
theoremₛ nested_point (hw : M.IsOmega w) (power : pow P w)
    (op : Open_d M w P U) (fn : M.IsSetFunctionFromTo pairs H w Q)
    (good : ∀ i C, ent i C H → Clopen_d M w P C ∧ Rich_d pairs w P U C)
    (step : ∀ i j A B, M.SuccessorOf j i → ent i A H → ent j B H → M.MemberSubset B A) :
    ∃ x, M.mem x P ∧ ¬ M.mem x U ∧ ∀ i C, ent i C H → M.mem x C := by
  apply Classical.byContradiction
  intro no
  let ρ := ((Definable.nilEnv w).push U).push H
  let φ : BinarySchema 2 := {
    code := closedₛ gone_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel n x : φ.denote ρ n x ↔ Gone_d M U H n x :=
    readₛ gone_sat_l M Z.1 ((ρ.push n).push x)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨b,hb,lost⟩ := sweep_formula Z hw power (full hw P) φ ρ (by
    intro x xp
    by_cases xu : M.mem x U
    · obtain_dep ⟨n,hn,h⟩ := op.2 x xu
      exact ⟨n,hn,n,hn,fun y hy e => (rel n y).mpr (.inl (h y hy e))⟩
    have miss : ∃ i C, ent i C H ∧ ¬ M.mem x C :=
      Classical.byContradiction fun none => no ⟨x,xp,xu,fun i C ic =>
        Classical.byContradiction fun xc => none ⟨i,C,ic,xc⟩⟩
    obtain_dep ⟨i,C,ic,xc⟩ := miss
    obtain_dep ⟨n,hn,d⟩ := (good i C ic).1.2
    exact ⟨i,fn.input_mem_of_pairMember ic,n,hn,fun y _ e =>
      (rel i y).mpr (.inr ⟨C,ic,fun yc => xc (d y yc x xp (flip e))⟩)⟩)
  obtain_dep ⟨B,_,bb⟩ := fn.2.2 b hb
  obtain ⟨cl,rich⟩ := good b B bb
  obtain_dep ⟨x,xb,xu⟩ := rich_point Z hw rich
  obtain_dep ⟨i,ib,r⟩ := lost x (cl.1 x xb)
  obtain_dep ⟨C,ic,xc⟩ := ((rel i x).mp r).resolve_left xu
  exact xc (nested Z hw fn step b hb B bb i ib C ic x xb)

end CantorMass
end InfinitaryCombinatorics.CountableSupport
