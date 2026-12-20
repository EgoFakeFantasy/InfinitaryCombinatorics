import MathiasMadNames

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
set_predicate MathiasBreaksOld_d / mathiasBreaksOld_m () bound in M using I :=
  ⟪∀ ω b δ F K γ D V, Formula.satisfies_isOmega_iff(ω) → mathiasHistory_sat_l(ω, b, δ, F, K) →
    (∃ i, i ∈ γ) → entry_sat_l(γ, D, F) → entry_sat_l(γ, V, K) →
    ∀ A w a, madFamily_sat_l(ω, A) → check_sat_l(b, ω, w) → check_sat_l(b, A, a) →
    force_all_anchor_sat_l[⟨losesMad_m (.bound 1) .newest, losesMad_m_freeClosed _ _ rfl rfl⟩]
      (rowₛ[a,w], D, V, D)⟫

noncomputable def mathiasBreaksOld : Sentence :=
  ⟨mathiasBreaksOld_m, mathiasBreaksOld_m_freeClosed⟩

/-- Every nonzero row of the countable-support Mathias iteration
destroys every old MAD, without CH or a cofinality hypothesis. This is
the zero-prefix instance of the name theorem, since the zero row is
trivial and its top is still top at the later row. -/
theorem derives_mathiasBreaksOld : Derives ZFC mathiasBreaksOld := by
  apply derive_on_countable_grounds
  intro G z enum onto η
  apply (mathiasBreaksOld_sat_l (pairing z) z.1 η).mpr
  intro ω b δ F K γ D V hw history nonzero hd hv A w a mad cw ca p hp np
  have hzf := ZFC.models_zf_l z
  have hkp := ZF.modelsKP hzf
  have it := read_mathias_history z history
  have ord := it.1.conditions.1.mem ((it.1.conditions.2.2 γ).mpr ⟨D, hd⟩)
  have bg := ord.empty_mem_of_nonempty hkp nonzero it.1.empty
  obtain_dep ⟨B, R, hb, hr⟩ := prefix_rows z it.1 hd bg
  have st := it.1.stages b B R hb hr
  have row := it.1.stages γ D V hd hv
  have nw := check_name_l G (check_range_l G hzf) st.base cw
  have na := check_name_l G (check_range_l G hzf) st.base ca
  have nb : b ≠ B := fun e => KP.mem_irrefl_d hkp B (e ▸ st.base)
  have zero : Forces_d G B R B (madFamily_m (.bound 1) .newest)
      (⟨Surface.sp_cons a (Surface.sp_cons w Fin.elim0), fun _ => B⟩ : Env G 2) b := by
    apply forces_countable_l st.order hzf enum onto (madFamily_m (.bound 1) .newest)
      (madFamily_m_freeClosed _ _ rfl rfl) _ (Fin.cases na (Fin.cases nw (fun i => Fin.elim0 i))) st.base nb
    intro U gen _ ξ val
    obtain_dep ⟨ez, e, chk, fam⟩ :=
      Miller.checked_zero z (fun _ C => MadFamily_d (pairing C)) (madFamily_m (.bound 1) .newest)
        (fun _ C ρ => madFamily_sat_l (pairing C) C.1 ρ (.bound 1) .newest)
        it.1.empty st gen mad
    have ew : ξ.bound 1 = e ω := qval_unique_l (val 1) (chk ω w cw)
    have ea : ξ.bound 0 = e A := qval_unique_l (val 0) (chk A a ca)
    apply (madFamily_sat_l (pairing ez) ez.1 ξ (.bound 1) .newest).mpr
    change MadFamily_d _ (ξ.bound 1) (ξ.bound 0)
    rw [ew, ea]
    exact fam
  have sat := FirstOrderSemantics.sound_l z derives_mathiasBreaksPrefix
  rw [Structure.satisfiesSentence_iff] at sat
  have top := (mathiasBreaksPrefix_sat_l G z.1 (Definable.nilEnv ω)).mp (sat (fun _ => ω))
    ω b δ F K b γ B R D V w a hw history bg hb hr hd hv cw na b st.base zero
  have link := it.1.links b γ B R D V hb hr hd hv (ord.transitive.memberSubset bg)
  apply forces_countable_l row.order hzf enum onto (losesMad_m (.bound 1) .newest)
    (losesMad_m_freeClosed _ _ rfl rfl) _ (Fin.cases (row_name_l link na)
      (Fin.cases (row_name_l link nw) (fun i => Fin.elim0 i))) hp np
  intro U gen gp ξ val
  exact (forcing_closed_truth_l hzf row.order gen (losesMad_m (.bound 1) .newest)
    (losesMad_m_freeClosed _ _ rfl rfl)
    (⟨Surface.sp_cons a (Surface.sp_cons w Fin.elim0), fun _ => D⟩ : Env G 2) ξ val).mp
      ⟨b, gen.upward p b gp row.base (row.top p hp), top⟩

end Values

end InfinitaryCombinatorics.CountableSupport
