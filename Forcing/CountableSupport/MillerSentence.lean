import MillerFullValues
import SmallSentences

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Values

variable (I : kpair_convention_l.Interpretation M) in
set_predicate MillerValues_d / millerValues_m () bound in M using I :=
  ⟪∃ w k g Q, baseValues_sat_l(w, k, g, Q) ∧ unbLeast_sat_l(w, k) ∧
    splitLeast_sat_l(w, k) ∧ domLeast_sat_l(w, g) ∧ reapLeast_sat_l(w, k)⟫

noncomputable def millerValues : Sentence := ⟨millerValues_m, millerValues_m_freeClosed⟩

theorem miller_values_generic {ω κ γ P b δ F K D V} {ρ : Env M 0}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (ground : GroundCH_d pairs ω κ γ P)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema Miller.formula)) ρ δ F K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K)
    {U} (gen : Generic_d M D V D U) (η : Env (extension_l M zf D V D U) 0) :
    Formula.satisfies η millerValues_m := by
  obtain ⟨hw, one, two, power, ch⟩ := ground
  obtain_dep ⟨nz, e, _, _, _, nat, first, second, _, ub, split, dom, reap, Q, py, size⟩ :=
    Miller.exact_values Z enum onto hw one two power ch it hd hv gen
  exact (millerValues_sat_l (pairing nz) nz.1 η).mpr
    ⟨e ω, e κ, e γ, Q, ⟨nat, first, second, py, size⟩, ub, split, dom, reap⟩

/-- Build the CH ground, run the actual Miller iteration and interpret
the joint sentence in its quotient extension. -/
theorem miller_values_model : ∃ N : Structure.{1}, N.Models (withSentence millerValues) := by
  obtain_dep ⟨G, z, count, w, k, g, P, data⟩ := ch_ground
  obtain_dep ⟨enum, onto⟩ := count
  obtain_dep ⟨δ, b, F, K, D, V, _, it, hd, hv⟩ := Miller.iteration z data.1 data.2.2.1.1
  have st := it.1.stages g D V hd hv
  obtain_dep ⟨U, gen, _⟩ := internal_generic_l st.order enum onto st.base
    (fun eq => KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l z)) D (eq ▸ st.base))
  let N := extension_l G (ZFC.models_zf_l z) D V D U
  have nz := preserves_zfc_l st.order z gen
  refine ⟨N, nz.1, fun s hs => ?_⟩
  rcases hs with h | rfl
  · exact nz.2 s h
  rw [Structure.satisfiesSentence_iff]
  exact fun f => miller_values_generic z enum onto data it hd hv gen ⟨Fin.elim0, f⟩

theorem miller_values_consistent : Consistent (withSentence millerValues) := by
  obtain ⟨_, h⟩ := miller_values_model
  exact FirstOrderSemantics.consistent_l h

end Values

end InfinitaryCombinatorics.CountableSupport
