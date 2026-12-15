import MillerMadPreservation
import MillerOmegaTwoExact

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
section
variable (I : kpair_convention_l.Interpretation M)

set_predicate MillerMad_d / millerMad_m () bound in M using I :=
  ⟪∃ w k g Q, baseValues_sat_l(w, k, g, Q) ∧ unbLeast_sat_l(w, k) ∧
    splitLeast_sat_l(w, k) ∧ domLeast_sat_l(w, g) ∧ reapLeast_sat_l(w, k) ∧
    madLeast_sat_l(w, k) ∧ ∃ A, Formula.satisfies_cardinalLessOrEqual_iff(A, k) ∧
      diagonalMad_sat_l(w, A)⟫

set_predicate MillerMadForced_d / millerMadForced_m () bound in M using I :=
  ⟪∀ ω κ γ P b δ F K D V, groundCH_sat_l(ω, κ, γ, P) →
    millerHistory_sat_l(ω, b, δ, F, K) → entry_sat_l(γ, D, F) → entry_sat_l(γ, V, K) →
    force_all_anchor_sat_l[⟨millerMad_m, millerMad_m_freeClosed⟩] (rowₛ[], D, V, D)⟫

end

noncomputable def millerMadForced : Sentence := ⟨millerMadForced_m, millerMadForced_m_freeClosed⟩

noncomputable def millerMad : Sentence := ⟨millerMad_m, millerMad_m_freeClosed⟩

/-- The input family is fixed in the CH ground. Its checked image is
the upper-bound witness for 𝔞, in the very extension giving the other
five values. No external countability hypothesis appears here. No bound from a second forcing model is imported. -/
theorem miller_mad_generic {ω κ γ P A b δ F K D V} {ρ : Env M 0}
    (ground : GroundCH_d pairs ω κ γ P) (fam : DiagonalMad_d pairs ω A)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema Miller.formula)) ρ δ F K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K)
    {U} (gen : Generic_d M D V D U) (η : Env (extension_l M zf D V D U) 0) :
    Formula.satisfies η millerMad_m := by
  obtain ⟨hw, one, two, power, ch⟩ := ground
  obtain_dep ⟨nz, e, chk, full, inj, nat, first, second, _, ub, split, dom, reap, Q, py, size⟩ :=
    Miller.omega_two_exact Z hw one two power ch it hd hv gen
  let N := extension_l M zf D V D U
  have keep := miller_preserves_mad Z hw fam it hd hv gen nz e chk
  have sub : M.MemberSubset A P := fun a ha => (power a).mpr (fam.1.2.1 a ha).1
  obtain_dep ⟨f, hf⟩ := ZF.exists_inclusionInjection zf pairs sub
  obtain_dep ⟨g, hg⟩ := ch.2.symm zf pairs
  obtain_dep ⟨h, hh⟩ := ZF.exists_compositionInjection zf pairs hf hg.1
  have cap : N.CardinalLessOrEqual (pairing nz) (e A) (e κ) :=
    ⟨e h, image_injection_l e inj full hh⟩
  have least : LeastSize (pairing nz) (e κ) (MadFamily_d (pairing nz) (e ω)) := by
    refine ⟨ub.1, ⟨e A, cap, keep.1⟩, ?_⟩
    intro μ lt B small mad
    obtain_dep ⟨X, tiny, unb⟩ := unbounded_of_mad nz nat (ub.1.1.mem lt) small mad
    exact ub.2.2 μ lt X tiny unb
  exact (millerMad_sat_l (pairing nz) nz.1 η).mpr
    ⟨e ω, e κ, e γ, Q, ⟨nat, first, second, py, size⟩, ub, split, dom, reap, least, e A, cap, keep⟩

/-- Model transfer with an explicitly given countable ground.
The family is chosen before the iteration and the generic filter. -/
theorem miller_mad_over {w k g P}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (data : GroundCH_d pairs w k g P) :
    ∃ N : Structure.{u}, N.Models (withSentence millerMad) := by
  obtain_dep ⟨A, fam⟩ := one_hit_of_ch Z data.1 data.2.1 data.2.2.2.1 data.2.2.2.2
  obtain_dep ⟨δ, b, F, K, D, V, _, it, hd, hv⟩ := Miller.iteration Z data.1 data.2.2.1.1
  have st := it.1.stages g D V hd hv
  obtain_dep ⟨U, gen, _⟩ := internal_generic_l st.order enum onto st.base
    (fun eq => KP.mem_irrefl_d kp D (eq ▸ st.base))
  let N := extension_l M zf D V D U
  have nz := preserves_zfc_l st.order Z gen
  refine ⟨N, nz.1, fun s hs => ?_⟩
  rcases hs with h | rfl
  · exact nz.2 s h
  rw [Structure.satisfiesSentence_iff]
  exact fun f => miller_mad_generic Z data (A := A) fam it hd hv gen ⟨Fin.elim0, f⟩

theorem miller_mad_model : ∃ N : Structure.{1}, N.Models (withSentence millerMad) := by
  obtain_dep ⟨_, z, count, _, _, _, _, data⟩ := ch_ground
  obtain_dep ⟨enum, onto⟩ := count
  exact miller_mad_over z enum onto data

theorem miller_mad_consistency : Consistent (withSentence millerMad) := by
  obtain ⟨_, h⟩ := miller_mad_model
  exact FirstOrderSemantics.consistent_l h

/-- CH gives 𝔟 = 𝔰 = 𝔯 = 𝔞 = ℵ₁ < 𝔡 = 𝔠 = ℵ₂ at the ground ℵ₂ row,
with a diagonalizing MAD of minimum size. -/
theorem derives_millerMadForced : Derives ZFC millerMadForced := by
  apply derive_on_countable_grounds
  intro G z enum onto η
  apply (millerMadForced_sat_l (pairing z) z.1 η).mpr
  intro ω κ γ P b δ F K D V ground history hd hv p hp nz
  obtain_dep ⟨A, fam⟩ := one_hit_of_ch z ground.1 ground.2.1 ground.2.2.2.1 ground.2.2.2.2
  have it := read_history z history
  have row := it.1.stages γ D V hd hv
  apply forces_countable_l row.order (ZFC.models_zf_l z) enum onto millerMad_m
    millerMad_m_freeClosed _ (fun i => Fin.elim0 i) hp nz
  intro U gen _ ξ _
  exact miller_mad_generic z ground (A := A) fam it hd hv gen ξ

end Values

end InfinitaryCombinatorics.CountableSupport
