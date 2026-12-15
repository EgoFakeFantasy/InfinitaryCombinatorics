import HullAdvance
import YesMetaZFC.SetTheory.CumulativeOmega

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

variable {ω : M.Domain}

/-- All internally bounded subsets must be available, including
subsets of nonstandard finite ordinals. -/
theorem finite_requests (hw : M.IsOmega ω) :
    ∃ F, M.CardinalLessOrEqual pairs F ω ∧
      ∀ L n, M.mem n ω → M.MemberSubset L n → M.mem L F := by
  obtain_dep ⟨P, power⟩ := ZF.exists_powerSet zf ω
  let η := (Definable.nilEnv ω).push ω
  let ψ : UnarySchema 1 := {
    code := closedₛ .existsE (.conj (.mem .newest (.bound 2)) (Formula.subset (.bound 1) .newest)) }
  obtain_dep ⟨F, cut⟩ := ZF.separation_exists_d zf ψ η P
  have law L : M.mem L F ↔ M.mem L P ∧ ∃ n, M.mem n ω ∧ M.MemberSubset L n := by
    rw [cut]
    simp only [ψ, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, Formula.satisfies_subset_iff]
    rfl
  refine ⟨F, ?_, fun L n hn sub => (law L).mpr
    ⟨(power L).mpr (fun i hi => (hw.isOrdinal kp).transitive n hn i (sub i hi)), n, hn, sub⟩⟩
  let φ : BinarySchema 0 := { code := closedₛ Formula.subset .newest (.bound 1) }
  let ρ := Definable.nilEnv ω
  have test n L : φ.denote ρ n L ↔ M.MemberSubset L n :=
    readₛ Formula.satisfies_subset_iff ((ρ.push n).push L) .newest (.bound 1)
  have id (n : M.Domain) : M.CardinalLessOrEqual pairs n n :=
    ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  refine ZFC.countable_cover_l pairs Z hw φ ρ (id ω) ?_ ?_
  · intro n hn D sep
    obtain_dep ⟨Q, pow⟩ := ZF.exists_powerSet zf n
    have fin := ZF.finite_power_l zf pairs hw ⟨n, hn, id n⟩ pow
    exact ZF.finite_countable_l pairs zf hw (ZF.finite_subset_l pairs zf fin
      (fun L hl => (pow L).mpr ((test n L).mp ((sep L).mp hl).2)))
  intro L hl
  obtain_dep ⟨n, hn, sub⟩ := ((law L).mp hl).2
  exact ⟨n, hn, (test n L).mpr sub⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
