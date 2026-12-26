import InfinitaryCombinatorics.InnerModel.Lists.PredicateLevels
import InfinitaryCombinatorics.InnerModel.Guessing.WeakSentence

/-! # Failure of W forces limit cardinality in all small predicate universes

Fix the actual successor μ in the ambient model. The widths of the
tables are bounded in cardinality by χ. Their rank parameters use an
arbitrary fixed ordinal ρ below μ. This distinction allows the argument
to exclude every last cardinal of J[A] below μ, even a collapsed one.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}}


section
variable (p : M.Models KP)
local_alias "I" => kp_pair_l p

set_predicate BoundedLimits / boundedLimits_m (μ) in M using p,I,p.1 :=
  ⟪∀ i ∈ μ, ∀ A, BinaryOn(A,i) → PredicateLimit(A,μ)⟫

set_predicate WeakDichotomyLaw / weakDichotomyLaw_m () in M using p,I,p.1 :=
  ⟪∀ w χ μ ν, Formula.satisfies_isOmega_iff(w) → w ∈ χ →
    Formula.satisfies_isCardinal_iff(χ) → hartogs_sat_l(μ,χ) → hartogs_sat_l(ν,w) →
    ObjectW(w,ν,μ) ∨ BoundedLimits(μ)⟫

set_predicate MeetingDichotomyLaw / meetingDichotomyLaw_m () in M using p,I,p.1 :=
  ⟪∀ w χ μ ν, Formula.satisfies_isOmega_iff(w) → w ∈ χ →
    Formula.satisfies_isCardinal_iff(χ) → hartogs_sat_l(μ,χ) → hartogs_sat_l(ν,w) →
    HasMeeting(w,ν,χ) → LocalPr(w,μ,ν) ∨ BoundedLimits(μ)⟫

end

def weakDichotomy : Sentence := ⟨weakDichotomyLaw_m,weakDichotomyLaw_m_freeClosed⟩

theoremₛ weakDichotomy_iff (Z : M.Models ZF) :
    M.SatisfiesSentence weakDichotomy ↔ WeakDichotomyLaw (ZF.modelsKP Z) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed weakDichotomy f).symm.trans
    (weakDichotomyLaw_sat_l (ZF.modelsKP Z) (⟨Fin.elim0,f⟩ : Env M 0))

def meetingDichotomy : Sentence := ⟨meetingDichotomyLaw_m,meetingDichotomyLaw_m_freeClosed⟩

theoremₛ meetingDichotomy_iff (Z : M.Models ZF) :
    M.SatisfiesSentence meetingDichotomy ↔ MeetingDichotomyLaw (ZF.modelsKP Z) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed meetingDichotomy f).symm.trans
    (meetingDichotomyLaw_sat_l (ZF.modelsKP Z) (⟨Fin.elim0,f⟩ : Env M 0))

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable {w χ μ ρ ν A Y : M.Domain}

theoremₛ weak_dichotomy (levels : PredicateLevelsLaw k) : WeakDichotomyLaw k := by
  intro a c t n ha ac cc next one
  by_cases weak : ObjectW I a n t
  · exact .inl weak
  right
  intro i it B rel
  obtain_dep ⟨X,lev⟩ := ja_value_exists_l K B t
  apply predicateLimit_of_tail Z next cc.1
  intro r rt cr
  obtain_dep ⟨capture,clubs⟩ := levels a c t ha ac cc next i it B X rel lev r rt
  have missing : ¬ Numbered I r t X := fun ok =>
    weak (w_of_ordinal_late C ha ac cc next one rt cr
      (LevelClubs.late C (clubs cr ok) ha (omega_one_gt C ha one) next.1))
  obtain_dep ⟨d,cut⟩ := number_cut Z next.1 rt lev missing
  exact ⟨d,cut.2.1,NumberCut.hartogs Z cut next rt capture⟩

/-- The point at which an injection is lost is the very same ordinal
for the full class and its height μ truncation. -/
theoremₛ exact_number_cut (levels : PredicateLevelsLaw k)
    (hw : M.IsOmega w) (wc : M.mem w χ) (cc : M.IsCardinal I χ)
    (next : M.IsHartogsNumber I μ χ) (bound : BoundedLimits k μ)
    {i : M.Domain} (im : M.mem i μ) (rel : M.IsSetRelationOn I A i)
    (lev : Ja_value_d A μ Y) (rm : M.mem ρ μ) :
    ∃ d, NumberCut I ρ μ Y d ∧ PredicateHartogs k A ρ d := by
  obtain_dep ⟨d,dm,ht⟩ := bound i im A rel ρ rm
  have eq := (levels w χ μ hw wc cc next i im A Y rel lev ρ rm).1
  have ry := ja_value_ordinals_l K next.1 lev ρ rm
  have rd := (ht.2 _ (next.1.mem rm)).mpr ((eq _ rm).mpr (indexed_self Z next.1 lev ry))
  exact ⟨d,⟨rd,dm,fun b bm => (eq b bm).symm.trans (ht.2 b (next.1.mem bm)).symm⟩,ht⟩

theoremₛ meeting_dichotomy (law : WeakDichotomyLaw k) : MeetingDichotomyLaw k := by
  intro w c t n hw wc cc next one meet
  rcases law w c t n hw wc cc next one with weak | limit
  · exact .inl (pr_of_g C hw wc cc next one meet (g_of_w C hw wc cc next one meet weak))
  exact .inr limit

theoremₛ weakDichotomy_of_levels_derives :
    Derives ZFC (implication predicateLevels weakDichotomy) := by
  apply Jensen.of_models (.zf .extensionality)
  intro N h
  let z := ZFC.models_zf_l h
  rw [implication_iff,predicateLevels_iff z,weakDichotomy_iff z]
  exact weak_dichotomy h

theoremₛ meetingDichotomy_of_weak_derives :
    Derives ZFC (implication weakDichotomy meetingDichotomy) := by
  apply Jensen.of_models (.zf .extensionality)
  intro N h
  let z := ZFC.models_zf_l h
  rw [implication_iff,weakDichotomy_iff z,meetingDichotomy_iff z]
  exact meeting_dichotomy h

end InfinitaryCombinatorics.DoddJensen.Guessing
