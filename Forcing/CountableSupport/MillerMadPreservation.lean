import MillerMad
import MillerArbitraryGround
import MadTightCH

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

set_predicate DiagonalMad_d / diagonalMad_m (w A) in M using I :=
  ⟪madFamily_sat_l(w, A) ∧ oneHit_sat_l(w, A)⟫

set_predicate DiagonalMadCH_d / diagonalMadCH_m () bound in M using I :=
  ⟪∀ w k P, Formula.satisfies_isOmega_iff(w) → hartogs_sat_l(k, w) →
    Formula.satisfies_isPowerSet_iff(P, w) → Formula.satisfies_isCardinalOf_iff(k, P) →
    ∃ A, diagonalMad_sat_l(w, A)⟫

set_predicate MillerKeepsMad_d / millerKeepsMad_m () bound in M using I :=
  ⟪∀ ω A b δ F K i D V w a, Formula.satisfies_isOmega_iff(ω) → diagonalMad_sat_l(ω, A) →
    millerHistory_sat_l(ω, b, δ, F, K) → entry_sat_l(i, D, F) → entry_sat_l(i, V, K) →
    check_sat_l(b, ω, w) → check_sat_l(b, A, a) →
    force_all_anchor_sat_l[⟨diagonalMad_m (.bound 1) .newest, diagonalMad_m_freeClosed _ _ rfl rfl⟩]
      (rowₛ[a,w], D, V, D)⟫

end

noncomputable def diagonalMadCH : Sentence := ⟨diagonalMadCH_m, diagonalMadCH_m_freeClosed⟩
noncomputable def millerKeepsMad : Sentence := ⟨millerKeepsMad_m, millerKeepsMad_m_freeClosed⟩

/-- The old diagonalizing family exists under CH, separately from
any forcing history. -/
theorem derives_diagonalMadCH : Derives ZFC diagonalMadCH := by
  apply FirstOrderSemantics.complete_l extensionality
  intro G z
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (diagonalMadCH_sat_l (pairing z) z.1 (⟨Fin.elim0, f⟩ : Env G 0)).mpr
  intro w k P hw one power ch
  exact one_hit_of_ch z hw one power ch

/-- No CH here. For every length, row, condition and checked old
diagonalizing MAD, the latter remains such a family. -/
theorem derives_millerKeepsMad : Derives ZFC millerKeepsMad := by
  apply derive_on_countable_grounds
  intro G z enum onto η
  apply (millerKeepsMad_sat_l (pairing z) z.1 η).mpr
  intro ω A b δ F K i D V w a hw fam history hd hv cw ca p hp nz
  have it := read_history z history
  have row := it.1.stages i D V hd hv
  have hzf := ZFC.models_zf_l z
  have nw := check_name_l G (check_range_l G hzf) row.base cw
  have na := check_name_l G (check_range_l G hzf) row.base ca
  apply forces_countable_l row.order hzf enum onto (diagonalMad_m (.bound 1) .newest)
    (diagonalMad_m_freeClosed _ _ rfl rfl) _ (Fin.cases na (Fin.cases nw (fun i => Fin.elim0 i))) hp nz
  intro U gen gp ξ val
  have ez := preserves_zfc_l row.order z gen
  obtain_dep ⟨e, chk, full, inj⟩ := check_map_l row.order hzf gen
    (gen.upward p b gp row.base (row.top p hp))
  have ew : ξ.bound 1 = e ω := qval_unique_l (val 1) (chk ω w cw)
  have ea : ξ.bound 0 = e A := qval_unique_l (val 0) (chk A a ca)
  apply (diagonalMad_sat_l (pairing ez) ez.1 ξ (.bound 1) .newest).mpr
  change DiagonalMad_d _ (ξ.bound 1) (ξ.bound 0)
  rw [ew, ea]
  exact Miller.mad_all z enum onto hw it fam.1 fam.2 hd hv gen ez e chk full inj


/-- In any generic extension, with no external enumeration of the ground,
the checked embedding supplied by the caller preserves the family. -/
theorem miller_preserves_mad {ω A b δ F K i D V} {ρ : Env M 0}
    (hw : M.IsOmega ω) (fam : DiagonalMad_d pairs ω A)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema Miller.formula)) ρ δ F K)
    (hd : Entry_d M i D F) (hv : Entry_d M i V K)
    {U} (gen : Generic_d M D V D U)
    (ez : (extension_l M zf D V D U).Models ZFC)
    (e : M.Domain → (extension_l M zf D V D U).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) :
    DiagonalMad_d (pairing ez) (e ω) (e A) := by
  have st := it.1.stages i D V hd hv
  obtain_dep ⟨p, gp⟩ := gen.inhabited
  have hp := gen.proper p gp
  obtain_dep ⟨w, cw, _⟩ := zf_check_l M zf st.base ω
  obtain_dep ⟨a, ca, _⟩ := zf_check_l M zf st.base A
  have sat := FirstOrderSemantics.sound_l Z derives_millerKeepsMad
  rw [Structure.satisfiesSentence_iff] at sat
  have force := (millerKeepsMad_sat_l pairs Z.1 (Definable.nilEnv ω)).mp (sat (fun _ => ω))
    ω A b δ F K i D V w a hw fam (encode_history Z it) hd hv cw ca p hp.1 hp.2
  let N := extension_l M zf D V D U
  let η : Env N 2 := ((Definable.nilEnv (M := N) (e ω)).push (e ω)).push (e A)
  have val := (forcing_closed_truth_l zf st.order gen (diagonalMad_m (.bound 1) .newest)
    (diagonalMad_m_freeClosed _ _ rfl rfl)
    (⟨Surface.sp_cons a (Surface.sp_cons w Fin.elim0), fun _ => D⟩ : Env M 2) η
    (Fin.cases (chk A a ca) (Fin.cases (chk ω w cw) (fun j => Fin.elim0 j)))).mp ⟨p, gp, force⟩
  exact (diagonalMad_sat_l (pairing ez) ez.1 η (.bound 1) .newest).mp val

end Values

end InfinitaryCombinatorics.CountableSupport
