import InfinitaryCombinatorics.InnerModel.Lists.PredicateCardinals

/-! # Uniform approximation for bounded relation predicates

In the ordinal-bound form ρ may fail to be a cardinal even in J[A].
The two assertions about graphs are kept separate from the existence
of short clubs.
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

set_predicate PredicateLevelsLaw / predicateLevelsLaw_m () in M using p,I,p.1 :=
  ⟪∀ w χ μ, Formula.satisfies_isOmega_iff(w) → w ∈ χ →
    Formula.satisfies_isCardinal_iff(χ) → hartogs_sat_l(μ,χ) →
    ∀ i ∈ μ, ∀ A Y, BinaryOn(A,i) → Ja_value_d(A,μ,Y) →
    ∀ ρ ∈ μ, (∀ b ∈ μ, ClassIndexed(A,ρ,b) ↔ IndexedAt(ρ,Y,b)) ∧
      (χ ⊆ ρ → Numbered(ρ,μ,Y) → LevelClubs(ρ,μ,A))⟫

end

def predicateLevels : Sentence := ⟨predicateLevelsLaw_m,predicateLevelsLaw_m_freeClosed⟩

theoremₛ predicateLevels_iff (Z : M.Models ZF) :
    M.SatisfiesSentence predicateLevels ↔ PredicateLevelsLaw (ZF.modelsKP Z) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed predicateLevels f).symm.trans
    (predicateLevelsLaw_sat_l (ZF.modelsKP Z) (⟨Fin.elim0,f⟩ : Env M 0))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {A χ μ ρ Y d : M.Domain}

theoremₛ PredicateLevelsLaw.at_cardinal (h : PredicateLevelsLaw k) : BoundedLevelLaw k := by
  intro w c t hw wc cc ht i it R X rel lev
  have ct := (ht.2 c cc.1).mpr (ZF.exists_inclusionInjection Z I (fun _ m => m))
  exact (h w c t hw wc cc ht i it R X rel lev c ct).2 (fun _ m => m)

/-- No set in any later level can number an ordinal at or above this
cut. Outside μ we use the actual Hartogs test of the ambient model. -/
theoremₛ NumberCut.hartogs (cut : NumberCut I ρ μ Y d) (next : M.IsHartogsNumber I μ χ)
    (rm : M.mem ρ μ)
    (eq : ∀ b, M.mem b μ → (ClassIndexed k A ρ b ↔ IndexedAt I ρ Y b)) :
    PredicateHartogs k A ρ d := by
  obtain_dep ⟨_,rc⟩ := (next.2 ρ (next.1.mem rm)).mp rm
  refine ⟨next.1.mem cut.2.1,fun b ob => ⟨fun bd => ?_,fun h => ?_⟩⟩
  · have bm := next.1.transitive d cut.2.1 b bd
    exact (eq b bm).mpr ((cut.2.2 b bm).mpr bd)
  have bm : M.mem b μ := by
    obtain_dep ⟨_,_,inj⟩ := h
    exact (next.2 b ob).mpr (ZF.exists_compositionInjection Z I inj rc)
  exact (cut.2.2 b bm).mp ((eq b bm).mp h)

/-- It suffices to test sources from χ onwards. -/
theoremₛ predicateLimit_of_tail (next : M.IsHartogsNumber I μ χ)
    (co : M.IsOrdinal χ)
    (tail : ∀ ρ, M.mem ρ μ → M.MemberSubset χ ρ →
      ∃ t, M.mem t μ ∧ PredicateHartogs k A ρ t) : PredicateLimit k A μ := by
  intro b bm
  rcases KP.ordinal_trichotomy_l k (next.1.mem bm) co with e | lt | gt
  · exact tail b bm (e ▸ fun _ h => h)
  · have cm := (next.2 χ co).mpr (ZF.exists_inclusionInjection Z I (fun _ m => m))
    obtain_dep ⟨d,dm,cut⟩ := tail χ cm (fun _ h => h)
    let N := ja_model_l Z A
    let W := ja_model_zf_l Z A
    let J := kp_pair_l (ZF.modelsKP W)
    let r : N.Domain := ⟨b,ja_member_ordinal_l Z A (next.1.mem bm)⟩
    let q : N.Domain := ⟨χ,ja_member_ordinal_l Z A co⟩
    let u : N.Domain := ⟨d,ja_member_ordinal_l Z A cut.1⟩
    have hd := (predicateHartogs_iff Z A (a := q) (t := u)).mp cut
    obtain_dep ⟨t,ht⟩ := ZF.exists_hartogsNumber W J r
    have incl : N.MemberSubset r q := fun x h => co.transitive b lt x.val h
    have sub : N.MemberSubset t u := by
      intro x xt
      have ox := ht.1.mem xt
      obtain_dep ⟨_,xr⟩ := (ht.2 x ox).mp xt
      obtain_dep ⟨_,rq⟩ := ZF.exists_inclusionInjection W J incl
      exact (hd.2 x ox).mpr (ZF.exists_compositionInjection W J xr rq)
    have im := (ja_class_l Z A).inner_l
    have ot := (KP.kp_ord_image_l (ZF.modelsKP W) k Subtype.val im.inj im.full).mp ht.1
    refine ⟨t.val,?_,(predicateHartogs_iff Z A).mpr ht⟩
    rcases KP.ordinal_trichotomy_l k ot cut.1 with eq | lo | hi
    · exact eq.symm ▸ dm
    · exact next.1.transitive d dm _ lo
    exact (KP.mem_irrefl_d k d (sub u hi)).elim
  exact tail b bm ((next.1.mem bm).transitive χ gt)

end InfinitaryCombinatorics.DoddJensen.Guessing
