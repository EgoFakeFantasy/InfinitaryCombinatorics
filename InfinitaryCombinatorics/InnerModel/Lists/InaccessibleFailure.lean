import InfinitaryCombinatorics.InnerModel.Lists.WeakDichotomy
import InfinitaryCombinatorics.InnerModel.Lists.RankWitness

/-! # The bounded-predicate obstruction to failure of guessing

The same μ is used simultaneously for all predicates, for all small
transitive parameters, and for both failures. It is regular in the
ambient model. Its strong limit property is asserted only in J[A].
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

set_predicate BadGuess / badGuess_m (w χ μ ν) in M using p,I,p.1 :=
  ⟪Formula.satisfies_isOmega_iff(w) ∧ w ∈ χ ∧
    Formula.satisfies_isCardinal_iff(χ) ∧ hartogs_sat_l(μ,χ) ∧ hartogs_sat_l(ν,w) ∧
    (¬ ObjectW(w,ν,μ) ∨ (HasMeeting(w,ν,χ) ∧ ¬ LocalPr(w,μ,ν)))⟫

set_predicate InaccessibleAt / inaccessibleAt_m (w χ μ) in M using p,I,p.1 :=
  ⟪w ∈ μ ∧ Formula.satisfies_isRegularCardinal_iff(μ) ∧ BoundedLimits(μ) ∧
    BoundedStrong(μ) ∧ CapturesSmall(w,χ,μ)⟫

set_predicate InaccessibleFailureLaw / inaccessibleFailureLaw_m () in M using p,I,p.1 :=
  ⟪∀ w χ μ ν, BadGuess(w,χ,μ,ν) → InaccessibleAt(w,χ,μ)⟫

end

def inaccessibleFailure : Sentence := ⟨inaccessibleFailureLaw_m,inaccessibleFailureLaw_m_freeClosed⟩

theoremₛ inaccessibleFailure_iff (Z : M.Models ZF) :
    M.SatisfiesSentence inaccessibleFailure ↔ InaccessibleFailureLaw (ZF.modelsKP Z) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed inaccessibleFailure f).symm.trans
    (inaccessibleFailureLaw_sat_l (ZF.modelsKP Z) (⟨Fin.elim0,f⟩ : Env M 0))

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k


variable {w χ μ ν : M.Domain}

theoremₛ badGuess_limit (law : WeakDichotomyLaw k)
    (bad : BadGuess k w χ μ ν) : BoundedLimits k μ := by
  obtain_dep ⟨hw,wc,cc,next,one,fail⟩ := bad
  rcases fail with weak | ⟨meet,pr⟩
  · exact (law w χ μ ν hw wc cc next one).resolve_left weak
  exact (meeting_dichotomy C law w χ μ ν hw wc cc next one meet).resolve_left pr

theoremₛ inaccessible_at (bad : BadGuess k w χ μ ν)
    (lim : BoundedLimits k μ) (strong : BoundedStrong k μ) :
    InaccessibleAt k w χ μ := by
  obtain_dep ⟨hw,wc,cc,next,_⟩ := bad
  have inf : M.IsInfiniteCardinal I w χ := ⟨cc,subset_le C (cc.1.transitive w wc)⟩
  have reg := ZFC.hartogs_regular_l I C hw inf next
  have cm := (next.2 χ cc.1).mpr (subset_le C (fun _ m => m))
  have wm := next.1.transitive χ cm w wc
  exact ⟨wm,reg,lim,strong,capture_small C hw wm reg next strong⟩

/-- The conclusion applies simultaneously to every bounded relation,
with its actual cardinal and power computations. -/
theoremₛ InaccessibleAt.read {i A : M.Domain}
    (h : InaccessibleAt k w χ μ) (im : M.mem i μ) (rel : M.IsSetRelationOn I A i) :
    let N := ja_model_l Z A
    let J := kp_pair_l (ZF.modelsKP (ja_model_zf_l Z A))
    let t : N.Domain := ⟨μ,ja_member_ordinal_l Z A h.2.1.isCardinal.1⟩
    N.IsRegularCardinal J t ∧ N.IsStrongLimitCardinal J t := by
  exact ⟨predicate_regular Z A h.2.1,
    (predicateStrong_iff Z A h.2.1.isCardinal).mp (h.2.2.2.1 i im A rel)⟩


end InfinitaryCombinatorics.DoddJensen.Guessing
