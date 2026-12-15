import MillerForcingSentence

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Values

/-- Only closed ground sentences are reflected. We do not transfer a
generic filter or an extension along an elementary substructure. -/
theorem derive_on_countable_grounds {s : Sentence}
    (proof : ∀ N : Structure.{0}, N.Models ZFC → ∀ e : Nat → N.Domain, Function.Surjective e →
      ∀ η : Env N 0, Formula.satisfies η s.formula) : Derives ZFC s := by
  apply FirstOrderSemantics.complete_l extensionality
  intro G z
  rw [Structure.satisfiesSentence_iff]
  intro f
  obtain_dep ⟨N, _, theory, η, agree, enum, onto⟩ :=
    FirstOrderSemantics.countable_env_l G z.1 (⟨Fin.elim0, f⟩ : Env G 0)
  exact (agree s.formula s.freeClosed).mpr (proof N ((theory ZFC).mpr z) enum onto η)

/-- Object theorem, with no CH hypothesis. Every condition of every
row forces the checked family to remain ω-splitting. -/
theorem derives_millerSplittingForced : Derives ZFC millerSplittingForced := by
  apply derive_on_countable_grounds
  intro G z enum onto η
  apply (millerSplittingForced_sat_l G z.1 η).mpr
  intro ω X b δ F K i D V w x hw fam history hd hv cw cx p hp nz
  have it := read_history z history
  have row := it.1.stages i D V hd hv
  have hzf := ZFC.models_zf_l z
  have nw := check_name_l G (check_range_l G hzf) row.base cw
  have nx := check_name_l G (check_range_l G hzf) row.base cx
  apply forces_countable_l row.order hzf enum onto (omegaSplit_m (.bound 1) .newest)
    (omegaSplit_m_freeClosed _ _ rfl rfl) _ (Fin.cases nx (Fin.cases nw (fun i => Fin.elim0 i))) hp nz
  intro U gen _ ξ val
  obtain_dep ⟨ez, e, chk, good⟩ := Miller.omega_split_all z enum onto hw it fam hd hv gen
  have ew : ξ.bound 1 = e ω := qval_unique_l (val 1) (chk ω w cw)
  have ex : ξ.bound 0 = e X := qval_unique_l (val 0) (chk X x cx)
  apply (omegaSplit_sat_l _ ez.1 ξ (.bound 1) .newest).mpr
  change OmegaSplit_d _ (ξ.bound 1) (ξ.bound 0)
  rw [ew, ex]
  exact good

/-- ZFC proves that under CH every condition at the ground ℵ₂ row
of the countable-support Miller iteration forces the joint sentence. -/
theorem derives_millerValuesForced : Derives ZFC millerValuesForced := by
  apply derive_on_countable_grounds
  intro G z enum onto η
  apply (millerValuesForced_sat_l (pairing z) z.1 η).mpr
  intro ω κ γ P b δ F K D V ground history hd hv p hp nz
  have it := read_history z history
  have row := it.1.stages γ D V hd hv
  apply forces_countable_l row.order (ZFC.models_zf_l z) enum onto millerValues_m
    millerValues_m_freeClosed _ (fun i => Fin.elim0 i) hp nz
  intro U gen _ ξ _
  exact miller_values_generic z enum onto ground it hd hv gen ξ

end Values

end InfinitaryCombinatorics.CountableSupport
