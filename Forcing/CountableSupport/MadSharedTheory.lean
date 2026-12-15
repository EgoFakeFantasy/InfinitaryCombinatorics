import MillerTightMadForced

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
set_predicate SmallTightMad_d / smallTightMad_m () bound in M using I :=
  ⟪∃ w k A, Formula.satisfies_isOmega_iff(w) ∧ hartogs_sat_l(k, w) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(A, k) ∧ tightMad_sat_l(w, A)⟫

noncomputable def smallTightMad : Sentence := ⟨smallTightMad_m, smallTightMad_m_freeClosed⟩

noncomputable def noSmallTightMad : Sentence :=
  ⟨.neg smallTightMad.1, smallTightMad.2⟩

/-- The common base is ZFC plus 𝔡 = 𝔠 = ℵ₂. -/
def dcWith (s : Sentence) : SetTheory.Theory := fun t => withSentence dc t ∨ t = s

theorem miller_small_tight (h : M.Models (withSentence millerMad)) :
    M.Models (dcWith smallTightMad) := by
  have z : M.Models ZFC := ⟨h.1, fun t ht => h.2 t (Or.inl ht)⟩
  have input := h.2 millerMad (Or.inr rfl)
  rw [Structure.satisfiesSentence_iff] at input
  refine ⟨z.1, fun t ht => ?_⟩
  rw [Structure.satisfiesSentence_iff]
  intro f
  let η : Env M 0 := ⟨Fin.elim0, f⟩
  obtain_dep ⟨w, k, g, Q, base, _, _, dom, _, _, A, cap, fam⟩ :=
    (millerMad_sat_l (pairing z) z.1 η).mp (input f)
  rcases ht with (old | rfl) | rfl
  · have prev := z.2 t old
    rw [Structure.satisfiesSentence_iff] at prev
    exact prev f
  · exact (dc_sat_l (pairing z) z.1 η).mpr ⟨w, k, g, Q, base, dom⟩
  exact (smallTightMad_sat_l (pairing z) z.1 η).mpr
    ⟨w, k, A, base.1, base.2.1, cap, fam.1, tight_of_one_hit z base.1 fam.1 fam.2⟩

/-- This implication uses the actual ℵ₂ lower bound on all MAD
families. It is not inferred from the destruction of the old ones. -/
theorem mathias_no_small_tight (h : M.Models (withSentence mathiasMad)) :
    M.Models (dcWith noSmallTightMad) := by
  have z : M.Models ZFC := ⟨h.1, fun t ht => h.2 t (Or.inl ht)⟩
  have input := h.2 mathiasMad (Or.inr rfl)
  rw [Structure.satisfiesSentence_iff] at input
  refine ⟨z.1, fun t ht => ?_⟩
  rw [Structure.satisfiesSentence_iff]
  intro f
  let η : Env M 0 := ⟨Fin.elim0, f⟩
  obtain_dep ⟨w, k, g, Q, base, _, _, dom, _, least⟩ :=
    (mathiasMad_sat_l (pairing z) z.1 η).mp (input f)
  rcases ht with (old | rfl) | rfl
  · have prev := z.2 t old
    rw [Structure.satisfiesSentence_iff] at prev
    exact prev f
  · exact (dc_sat_l (pairing z) z.1 η).mpr ⟨w, k, g, Q, base, dom⟩
  apply (Formula.satisfies_neg_iff η smallTightMad_m).mpr
  intro pos
  obtain_dep ⟨u, j, A, nat, one, cap, fam⟩ := (smallTightMad_sat_l (pairing z) z.1 η).mp pos
  have eq := z.1.eq_of_same_members w u (fun i => ⟨base.1.2 _ nat.1 i, nat.2 _ base.1.1 i⟩)
  subst u
  have first : M.IsHartogsNumber (pairing z) k w := base.2.1
  have other : M.IsHartogsNumber (pairing z) j w := one
  have same : k = j := by
    apply z.1.eq_of_same_members
    intro i
    exact ⟨fun hi => (other.2 i (first.1.mem hi)).mpr ((first.2 i (first.1.mem hi)).mp hi),
      fun hi => (first.2 i (other.1.mem hi)).mpr ((other.2 i (other.1.mem hi)).mp hi)⟩
  subst j
  exact least.2.2 k (successor_facts z base.1 first base.2.2.1).2.1 A cap fam.1

theorem tight_dc_models :
    (∃ N : Structure.{1}, N.Models (dcWith smallTightMad)) ∧
    (∃ N : Structure.{1}, N.Models (dcWith noSmallTightMad)) := by
  obtain ⟨G, yes⟩ := miller_mad_model
  obtain ⟨H, no⟩ := mathias_mad_model
  exact ⟨⟨G, miller_small_tight yes⟩, ⟨H, mathias_no_small_tight no⟩⟩

theorem tight_dc_consistency :
    Consistent (dcWith smallTightMad) ∧ Consistent (dcWith noSmallTightMad) := by
  obtain ⟨⟨_, yes⟩, ⟨_, no⟩⟩ := tight_dc_models
  exact ⟨FirstOrderSemantics.consistent_l yes, FirstOrderSemantics.consistent_l no⟩

/-- Neither existence nor nonexistence of a tight MAD of size at
most ℵ₁ follows even from ZFC + 𝔡 = 𝔠 = ℵ₂. -/
theorem tight_dc_independence :
    ¬ Derives (withSentence dc) smallTightMad ∧
    ¬ Derives (withSentence dc) noSmallTightMad := by
  obtain ⟨⟨G, yes⟩, ⟨H, no⟩⟩ := tight_dc_models
  constructor
  · intro proof
    have base : H.Models (withSentence dc) := ⟨no.1, fun t ht => no.2 t (.inl ht)⟩
    have pos := FirstOrderSemantics.sound_l base proof
    have neg := no.2 noSmallTightMad (.inr rfl)
    obtain ⟨a⟩ := H.nonempty
    rw [Structure.satisfiesSentence_iff] at pos neg
    exact (Formula.satisfies_neg_iff (Definable.nilEnv a) smallTightMad_m).mp
      (neg (fun _ => a)) (pos (fun _ => a))
  intro proof
  have base : G.Models (withSentence dc) := ⟨yes.1, fun t ht => yes.2 t (.inl ht)⟩
  have neg := FirstOrderSemantics.sound_l base proof
  have pos := yes.2 smallTightMad (.inr rfl)
  obtain ⟨a⟩ := G.nonempty
  rw [Structure.satisfiesSentence_iff] at pos neg
  exact (Formula.satisfies_neg_iff (Definable.nilEnv a) smallTightMad_m).mp
    (neg (fun _ => a)) (pos (fun _ => a))

end Values

end InfinitaryCombinatorics.CountableSupport
