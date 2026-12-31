import MillerTightMad
import MadIdealTrace

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Miller

open Mad RowQuotient
variable {ω A b δ F K γ D V : M.Domain} {U : M.Domain → Prop}
variable {ρ : Env M 0}
local_alias "iter" => Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula)) ρ δ F K
local_alias "later" => extension_l M zf D V D U

/-- Apply one-member diagonalization to the whole old ideal. All
witnesses for the new rows then come from that same ideal. -/
theorem tight_mad_of_one_hit {θ : UnarySchema 2}
    (hw : M.IsOmega ω) (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema θ)) ρ δ F K) (mad : MadFamily_d pairs ω A) (tight : Tight_d pairs ω A)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (carry : ∀ B, OneHit_d pairs ω B → OneHit_d (pairing ez) (e ω) (e B))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e) :
    MadFamily_d (pairing ez) (e ω) (e A) ∧ Tight_d (pairing ez) (e ω) (e A) ∧
      ∀ R, PositiveRows_d (pairing ez) (e ω) (e A) R →
        ∃ X, IdealSmall_d pairs ω A X ∧ HitsRows_d (later) (e ω) R (e X) := by
  have st := it.1.stages γ D V hd hv
  obtain_dep ⟨B, old, hit⟩ := ideal_diagonalization Z hw mad tight
  have good := carry B hit
  have small : ∀ X, X ∈ e B → IdealSmall_d (pairing ez) (e ω) (e A) X := by
    intro X hx
    obtain_dep ⟨x, xb, rfl⟩ := (full B X).mp hx
    exact small_checked Z ez e inj full ((old x).mp xb)
  have nat := image_omega_l (hEN := ez.1) e inj full zf
    (internal_foundation_l st.order zf gen) hw
    (fun C => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l ez)) C (e ω))
  have both := tight_and_maximal ez nat small good
  have checked : ∀ R, PositiveRows_d (pairing ez) (e ω) (e A) R →
      ∃ X, IdealSmall_d pairs ω A X ∧ HitsRows_d (later) (e ω) R (e X) := by
    intro R pos
    obtain_dep ⟨Y, hy, overlaps⟩ := good R (positive_over_small ez nat small pos)
    obtain_dep ⟨X, hx, rfl⟩ := (full B Y).mp hy
    exact ⟨X, (old X).mp hx, overlaps⟩
  have mem {x y} : e x ∈ e y ↔ M.mem x y := image_member_l e inj full
  obtain_dep ⟨f, hf⟩ := mad.1
  refine ⟨⟨⟨e f, image_injection_l e inj full hf⟩, ?_, ?_,
    both.2⟩, both.1, checked⟩
  · intro a ha
    obtain_dep ⟨x, hx, rfl⟩ := (full A a).mp ha
    exact (infinite_iff e inj full).mpr (mad.2.1 x hx)
  intro a ha b' hb overlap
  obtain_dep ⟨x, hx, rfl⟩ := (full A a).mp ha
  obtain_dep ⟨y, hy, rfl⟩ := (full A b').mp hb
  apply congrArg e
  apply mad.2.2.1 x hx y hy
  intro n hn
  obtain_dep ⟨i, ix, iy, ni⟩ := overlap (e n) (mem.mpr hn)
  obtain_dep ⟨t, tx, rfl⟩ := (full x i).mp ix
  exact ⟨t, tx, mem.mp iy, mem.mp ni⟩


/-- For the given checked embedding, the same family is still MAD and
tight, even for new positive rows. In fact the witness can always
be chosen from the checked *ground* ideal. No countability of the
ambient model, CH, or bound on the length is assumed. -/
theorem tight_mad_all
    (hw : M.IsOmega ω) (it : iter) (mad : MadFamily_d pairs ω A) (tight : Tight_d pairs ω A)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e) :
    MadFamily_d (pairing ez) (e ω) (e A) ∧ Tight_d (pairing ez) (e ω) (e A) ∧
      ∀ R, PositiveRows_d (pairing ez) (e ω) (e A) R →
        ∃ X, IdealSmall_d pairs ω A X ∧ HitsRows_d (later) (e ω) R (e X) :=
  tight_mad_of_one_hit Z hw it mad tight hd hv gen ez e
    (fun _ hit => Values.miller_preserves_one_hit Z hw hit it hd hv gen ez e chk) full inj

end Miller

namespace Values

open Mad
section
variable (I : kpair_convention_l.Interpretation M)

set_predicate TightMad_d / tightMad_m (w A) in M using I :=
  ⟪madFamily_sat_l(w, A) ∧ tight_sat_l(w, A)⟫

set_predicate MillerKeepsTightMad_d / millerKeepsTightMad_m () bound in M using I :=
  ⟪∀ ω A b δ F K i D V w a, Formula.satisfies_isOmega_iff(ω) → tightMad_sat_l(ω, A) →
    millerHistory_sat_l(ω, b, δ, F, K) → entry_sat_l(i, D, F) → entry_sat_l(i, V, K) →
    check_sat_l(b, ω, w) → check_sat_l(b, A, a) →
    force_all_anchor_sat_l[⟨tightMad_m (.bound 1) .newest, tightMad_m_freeClosed _ _ rfl rfl⟩]
      (rowₛ[a,w], D, V, D)⟫

end

noncomputable def millerKeepsTightMad : Sentence := ⟨millerKeepsTightMad_m, millerKeepsTightMad_m_freeClosed⟩

/-- No CH here. For every length, row, condition and checked old
ideal-tight MAD, the latter remains such a family. -/
theorem derives_millerKeepsTightMad : Derives ZFC millerKeepsTightMad := by
  apply derive_on_countable_grounds
  intro G z enum onto η
  apply (millerKeepsTightMad_sat_l (pairing z) z.1 η).mpr
  intro ω A b δ F K i D V w a hw fam history hd hv cw ca p hp nz
  have it := read_history z history
  have row := it.1.stages i D V hd hv
  have hzf := ZFC.models_zf_l z
  have nw := check_name_l G (check_range_l G hzf) row.base cw
  have na := check_name_l G (check_range_l G hzf) row.base ca
  apply forces_countable_l row.order hzf enum onto (tightMad_m (.bound 1) .newest)
    (tightMad_m_freeClosed _ _ rfl rfl) _ (Fin.cases na (Fin.cases nw (fun i => Fin.elim0 i))) hp nz
  intro U gen gp ξ val
  have ez := preserves_zfc_l row.order z gen
  obtain_dep ⟨e, chk, full, inj⟩ := check_map_l row.order hzf gen
    (gen.upward p b gp row.base (row.top p hp))
  have ew : ξ.bound 1 = e ω := qval_unique_l (val 1) (chk ω w cw)
  have ea : ξ.bound 0 = e A := qval_unique_l (val 0) (chk A a ca)
  apply (tightMad_sat_l (pairing ez) ez.1 ξ (.bound 1) .newest).mpr
  change TightMad_d _ (ξ.bound 1) (ξ.bound 0)
  rw [ew, ea]
  have keep := Miller.tight_mad_all z hw it fam.1 fam.2 hd hv gen ez e chk full inj
  exact ⟨keep.1, keep.2.1⟩

end Values

end InfinitaryCombinatorics.CountableSupport
