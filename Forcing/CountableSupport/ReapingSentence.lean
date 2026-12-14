import MathiasReaping
import ValueSentences

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Values
section
variable (I : kpair_convention_l.Interpretation M)

set_predicate ReapLeast_d / reapLeast_m (w g) in M using I :=
  ⟪Formula.satisfies_isCardinal_iff(g) ∧
    (∃ A, Formula.satisfies_cardinalLessOrEqual_iff(A, g) ∧ reapingFamily_sat_l(w, A)) ∧
    ∀ μ ∈ g, ∀ A, Formula.satisfies_cardinalLessOrEqual_iff(A, μ) → ¬ reapingFamily_sat_l(w, A)⟫

set_predicate BSDRC_d / bsdrc_m () bound in M using I :=
  ⟪∃ w k g Q, baseValues_sat_l(w, k, g, Q) ∧ unbLeast_sat_l(w, g) ∧
    splitLeast_sat_l(w, g) ∧ domLeast_sat_l(w, g) ∧ reapLeast_sat_l(w, g)⟫

end

noncomputable def bsdrc : Sentence := ⟨bsdrc_m, bsdrc_m_freeClosed⟩

/-- The joint object sentence uses one pair of Hartogs numbers and one
omega for the continuum and all four least-size comparisons. -/
theorem mathias_reaping_model : ∃ N : Structure.{1}, N.Models (withSentence bsdrc) := by
  obtain_dep ⟨G, z, count, w, k, g, P, data⟩ := ch_ground
  obtain_dep ⟨enum, onto⟩ := count
  obtain ⟨hw, one, two, power, ch⟩ := data
  obtain_dep ⟨δ, b, F, K, D, V, _, it, hd, hv⟩ := Mathias.iteration z hw two.1
  have st := it.1.stages g D V hd hv
  obtain_dep ⟨U, gen, _⟩ := internal_generic_l st.order enum onto st.base
    (fun eq => KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l z)) D (eq ▸ st.base))
  obtain_dep ⟨nz, e, _, _, _, nat, first, second, _, ub, split, dom, reap, Q, py, size⟩ :=
    Mathias.omega_two_reaping z hw one two power ch it hd hv gen
  let N := extension_l G (ZFC.models_zf_l z) D V D U
  refine ⟨N, nz.1, fun s hs => ?_⟩
  rcases hs with h | rfl
  · exact nz.2 s h
  rw [Structure.satisfiesSentence_iff]
  intro f
  exact (bsdrc_sat_l (pairing nz) nz.1 (⟨Fin.elim0, f⟩ : Env N 0)).mpr
    ⟨e w, e k, e g, Q, ⟨nat, first, second, py, size⟩, ub, split, dom, reap⟩

theorem reaping_consistency : Consistent (withSentence bsdrc) := by
  obtain ⟨_, h⟩ := mathias_reaping_model
  exact FirstOrderSemantics.consistent_l h

end Values

end InfinitaryCombinatorics.CountableSupport
