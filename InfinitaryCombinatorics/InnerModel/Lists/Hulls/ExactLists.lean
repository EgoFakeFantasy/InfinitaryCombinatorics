import InfinitaryCombinatorics.InnerModel.Lists.Hulls.PowerLocal
import InfinitaryCombinatorics.InnerModel.Lists.Regular

/-! # Dodd–Jensen club lists with every cut on time

From local successor charts, use the actual bounded predicate or iterable
carrier. This is an ambient list theorem. No square sequence in the core
is postulated. Regular cardinals use the ZFC list theorem.
奇异后继直接使用局部图表的两个分支。正则情形沿用 ZFC 列表定理。
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


section
variable (I : kpair_convention_l.Interpretation M)

set_predicate SuccessorListLaw / successorListLaw_m () in M using I :=
  ⟪∀ w χ μ ν, Formula.satisfies_isOmega_iff(w) → hartogs_sat_l(ν,w) →
    ν ∈ χ → Formula.satisfies_isCardinal_iff(χ) → hartogs_sat_l(μ,χ) → ListLaw(χ,μ,ν)⟫

end

def successorLists : Sentence := ⟨successorListLaw_m,successorListLaw_m_freeClosed⟩

theoremₛ successorLists_iff (Z : M.Models ZF) :
    M.SatisfiesSentence successorLists ↔ SuccessorListLaw (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed successorLists f).symm.trans
    (successorListLaw_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0,f⟩ : Env M 0))


variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {w χ μ β N δ t a b c r d Y T R W E ξ l x y : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {P L g n o m : M.Domain}
variable {G' H' F' R' X' N' U' T' L' c' f h u v : M.Domain}

variable {S O Z' Q R₀ i' J : M.Domain}

variable {ν : M.Domain}

theoremₛ exact_from_charts (loc : LocalCharts k w χ μ H J R)
    (hw : M.IsOmega w) (wc : M.mem w χ) (cc : M.IsCardinal I χ)
    (next : M.IsHartogsNumber I μ χ) : ∃ Γ Q, ExactOn I w χ μ Γ Q := by
  have rows := loc.2.2.2.2.2
  rcases loc.2.2.1 with ⟨A,rel,_,lev⟩ | ⟨X,U,_,_,it,sub⟩
  · have cm := (next.2 χ cc.1).mpr (ZF.exists_inclusionInjection Z I (fun _ h => h))
    refine power_exact C hw wc cc next cm rel lev ?_
    intro ξ xm
    haveₛ⟨f,fh,_,inj⟩ := chart_injection k rows xm
    exact ⟨f,fh,(co_inj0_iff_l k).mpr inj⟩
  exact exact_board C hw wc cc next rows ⟨X,U,it,sub⟩

theoremₛ singular_board (charts : SuccessorChartsLaw k) (hw : M.IsOmega w)
    (cc : M.IsCardinal I χ) (sing : ∃ i, M.mem i χ ∧ M.IsCofinality I i χ)
    (next : M.IsHartogsNumber I μ χ) : M.mem w χ ∧ ∃ Γ Q, ExactOn I w χ μ Γ Q := by
  haveₛ⟨i,ic,cf⟩ := sing
  have wi := ra_limit_omega_l Z hw (cf.isRegularCardinal Z I).isLimitOrdinal
  have wc := KP.ordinal_mem_transitive_of_subset_l k (hw.isOrdinal k) (cc.1.mem ic)
    wi cc.1.transitive ic
  haveₛ⟨H,J,R,loc⟩ := charts w χ i μ hw cc cf ic next
  exact ⟨wc,exact_from_charts C loc hw wc cc next⟩

theoremₛ successor_lists (charts : SuccessorChartsLaw k) : SuccessorListLaw I := by
  intro w χ μ ν hw one nc cc next
  have wn := omega_one_gt C hw one
  have wc := cc.1.transitive ν nc w wn
  by_cases reg : M.IsRegularCardinal I χ
  · exact regular_lists C hw wc reg next (one.1.transitive _ wn) nc
  haveₛ⟨_,Γ,Q,board⟩ := singular_board C charts hw cc
    (singular_of_irregular C hw wc cc reg).2 next
  have inf : M.IsInfiniteCardinal I w χ :=
    ⟨cc,ZF.exists_inclusionInjection Z I (cc.1.transitive _ wc)⟩
  exact board.lists C hw cc.1 (ZFC.hartogs_regular_l I C hw inf next) wn

theoremₛ successorLists_derives : Derives noMeasurableTheory successorLists := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro N h
  obtain_dep ⟨c,_⟩ := models_iff.mp h
  let z := ZFC.models_zf_l c
  exact (successorLists_iff z).mpr (successor_lists c
    ((successorCharts_iff z).mp (FirstOrderSemantics.sound_l h successorCharts_derives)))

theoremₛ successorLists_lower_bound :
    Derives ZFC (implication (negated successorLists) innerMeasurable) :=
  lowerBound successorLists_derives

end InfinitaryCombinatorics.DoddJensen.Guessing
