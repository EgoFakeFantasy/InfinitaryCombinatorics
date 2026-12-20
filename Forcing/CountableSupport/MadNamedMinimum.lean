import MadSharedTheory
import MathiasMadAny

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Values

open Mad

variable (I : kpair_convention_l.Interpretation M) in
set_predicate MinimumFamily_d / minimumFamily_m (w k A) in M using I :=
  ⟪tightMad_sat_l(w, A) ∧ hartogs_sat_l(k, w) ∧ Formula.satisfies_cardinalLessOrEqual_iff(A, k) ∧
    ∀ μ ∈ k, ∀ B, Formula.satisfies_cardinalLessOrEqual_iff(B, μ) → ¬ madFamily_sat_l(w, B)⟫

/-- The bound is for this ground family, rather than an existentially
quantified MAD in a different model of the same arithmetic sentence. -/
theorem chosen_cap {ω κ γ P A} (ground : GroundCH_d pairs ω κ γ P)
    (fam : MadFamily_d pairs ω A) : M.CardinalLessOrEqual pairs A κ := by
  have sub : M.MemberSubset A P := fun a ha => (ground.2.2.2.1 a).mpr (fam.2.1 a ha).1
  obtain_dep ⟨f, hf⟩ := ZF.exists_inclusionInjection zf pairs sub
  obtain_dep ⟨g, hg⟩ := ground.2.2.2.2.2.symm zf pairs
  exact ZF.exists_compositionInjection zf pairs hf hg.1

/-- The named family still has size at most the checked first Hartogs
ordinal, and no MAD is smaller. The same ordinal is the first Hartogs
ordinal of the extension. -/
theorem forced_minimum (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {ω κ γ P A b δ F K D V a k w} (ground : GroundCH_d pairs ω κ γ P)
    (fam : TightMad_d pairs ω A) (cap : M.CardinalLessOrEqual pairs A κ)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema Miller.formula))
      (Definable.nilEnv ω) δ F K) (hd : Entry_d M γ D F) (hv : Entry_d M γ V K)
    (cw : Check_d M b ω w) (ck : Check_d M b κ k) (ca : Check_d M b A a) :
    ∀ p, M.mem p D → p ≠ D →
      Forces_d M D V D (minimumFamily_m (.bound 2) (.bound 1) .newest)
        (⟨Surface.sp_cons a (Surface.sp_cons k (Surface.sp_cons w Fin.elim0)), fun _ => D⟩ : Env M 3) p := by
  intro p hp np
  have row := it.1.stages γ D V hd hv
  have nw := check_name_l M (check_range_l M zf) row.base cw
  have nk := check_name_l M (check_range_l M zf) row.base ck
  have na := check_name_l M (check_range_l M zf) row.base ca
  apply forces_countable_l row.order zf enum onto (minimumFamily_m (.bound 2) (.bound 1) .newest)
    (minimumFamily_m_freeClosed _ _ _ rfl rfl rfl) _
    (Fin.cases na (Fin.cases nk (Fin.cases nw (fun i => Fin.elim0 i)))) hp np
  intro U gen _ ξ val
  obtain ⟨hw, one, two, power, ch⟩ := ground
  obtain_dep ⟨nz, e, chk, full, inj, nat, first, _, _, ub, _⟩ :=
    Miller.omega_two_exact Z hw one two power ch it hd hv gen
  have ew : ξ.bound 2 = e ω := qval_unique_l (val 2) (chk ω w cw)
  have ek : ξ.bound 1 = e κ := qval_unique_l (val 1) (chk κ k ck)
  have ea : ξ.bound 0 = e A := qval_unique_l (val 0) (chk A a ca)
  apply (minimumFamily_sat_l (pairing nz) nz.1 ξ (.bound 2) (.bound 1) .newest).mpr
  change MinimumFamily_d _ (ξ.bound 2) (ξ.bound 1) (ξ.bound 0)
  rw [ew, ek, ea]
  obtain_dep ⟨i, hi⟩ := cap
  have good := Miller.tight_mad_all Z hw it fam.1 fam.2 hd hv gen nz e chk full inj
  refine ⟨⟨good.1, good.2.1⟩, first, ⟨e i, image_injection_l e inj full hi⟩, fun μ lt B small mad => ?_⟩
  obtain_dep ⟨X, tiny, unb⟩ := unbounded_of_mad nz nat (ub.1.1.mem lt) small mad
  exact ub.2.2 μ lt X tiny unb

end Values

end InfinitaryCombinatorics.CountableSupport
