import QuotientStep
import UniformSplit

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

open YesMetaZFC.SetTheory.Internal

variable (M : Structure.{u}) in
set_predicate SplitsAll_d / splitsAll_m (ω X L) in M :=
  ⟪∀ Y ∈ L, infiniteReal_sat_l(ω, Y) → split_sat_l(ω, Y, X)⟫

noncomputable def splitFormula : Formula 1 3 :=
  splitsAll_m (.bound 2) (.bound 1) .newest

theorem split_closed : splitFormula.FreeClosed :=
  splitsAll_m_freeClosed _ _ _ rfl rfl rfl

variable {ω α B R b w X x N s : M.Domain}

def SplitMaster (ω b B R N X s : M.Domain) : Prop :=
  ∀ U, Generic_d M B R B U → U s → SplitsLift Z ω b B R N X U

/-- The semantic induction hypothesis has an internal forcing test.
The same name for the lifted hull serves every prefix generic. -/
theorem split_master_iff (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (row : Row_stage_d M α B R b) (hs : M.mem s B)
    (cw : Check_d M b ω w) (cx : Check_d M b X x) :
    SplitMaster Z ω b B R N X s ↔ ∃ μ, Ng_name_d M B N μ ∧
      Forces_d M B R B splitFormula ((((Definable.nilEnv b).push w).push x).push μ) s := by
  constructor
  · intro good
    obtain_dep ⟨μ, nh⟩ := ng_name_exists_l M zf B N
    refine ⟨μ, nh, ?_⟩
    have nw := check_name_l M (check_range_l M zf) row.base cw
    have nx := check_name_l M (check_range_l M zf) row.base cx
    apply forces_countable_l row.order zf enum onto splitFormula split_closed _
      (Fin.cases nh.1 (Fin.cases nx (Fin.cases nw (fun i => Fin.elim0 i)))) hs
      (fun h => KP.mem_irrefl_d kp B (h ▸ hs))
    intro U gen gs η val
    obtain_dep ⟨e, chk, _, _⟩ := check_map_l row.order zf gen (gen.upward s b gs row.base (row.top s hs))
    have ew : η.bound 2 = e ω := qval_unique_l (val 2) (chk ω w cw)
    have ex : η.bound 1 = e X := qval_unique_l (val 1) (chk X x cx)
    apply (splitsAll_sat_l _ η (.bound 2) (.bound 1) .newest).mpr
    change SplitsAll_d _ (η.bound 2) (η.bound 1) (η.bound 0)
    rw [ew, ex]
    intro Y hy
    exact good U gen gs e chk Y ((ng_value_l row.order zf gen nh (val 0) Y).mp hy)
  rintro ⟨μ, nh, forced⟩ U gen gs
  intro e chk Y yn big
  obtain_dep ⟨L, vl⟩ := name_value_l (R := R) (z := B) (U := U) nh.1
  let η := (((Definable.nilEnv L).push (e ω)).push (e X)).push L
  have sat := (forcing_closed_truth_l zf row.order gen splitFormula split_closed
    ((((Definable.nilEnv b).push w).push x).push μ) η
    (Fin.cases vl (Fin.cases (chk X x cx) (Fin.cases (chk ω w cw) (fun i => Fin.elim0 i))))).mp
      ⟨s, gs, forced⟩
  exact (splitsAll_sat_l _ η (.bound 2) (.bound 1) .newest).mp sat Y
    ((ng_value_l row.order zf gen nh vl Y).mpr yn) big
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
