import InfinitaryCombinatorics.InnerModel.Guessing.Assembly
import InfinitaryCombinatorics.InnerModel.Guessing.Multiples

/-! # Internal global guessing, including singular ambient cardinals

When θ is strictly smaller than the test length κ, its first θ points
lie below a member of the test. A meeting family at that ordinal
therefore produces the required early hit. Each row is bounded by
its own cardinality, so no regularity of μ is needed.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate SmallCover / smallCover_m (w θ x D) in M using I :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(D,x) ∧ Covers(w,θ,x,D)⟫

section
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w μ θ κ x : M.Domain}

theoremₛ cover_at (cm : M.IsCardinal I μ) (ct : M.IsCardinal I θ)
    (law : MeetingRange I w θ μ) (xm : M.mem x μ) :
    ∃ D, SmallCover I w θ x D := by
  obtain_dep ⟨ρ,cr,e⟩ := ZFC.cardinal_rep_l I C x
  have rm := lt_bound C cm cr.1 xm (equi_le C e)
  by_cases h : M.MemberSubset θ ρ
  · obtain_dep ⟨D,size,cov⟩ :=
      pull_hits C cr.1 (equi_le C (e.symm Z I)) (law ρ rm cr h)
    exact ⟨D,transLE C size (equi_le C e),cov⟩
  obtainₛ D, empty := ⟪∅[M]⟫
  refine ⟨D,subset_le C (fun y m => (empty y m).elim),fun y m => (empty y m).elim,?_⟩
  intro A ax ta
  exact (h (card_subset C ct cr.1
    (transLE C ta (transLE C (subset_le C ax) (equi_le C (e.symm Z I)))))).elim

theoremₛ global_law : GlobalLaw I := by
  intro w θ κ μ d hw it ck cm tk km cf wd law
  have sub := ck.1.transitive θ tk
  have ik : M.IsInfiniteCardinal I w κ := ⟨ck,transLE C it.2 (subset_le C sub)⟩
  have wm := lt_bound C cm (hw.isOrdinal k) km ik.2
  obtain_dep ⟨E,club,mul⟩ := multiples_club C hw (show M.IsUncountableCardinal I w μ from ⟨cm,wm⟩)
  let φ : BinarySchema 2 := ⟨closedₛ smallCover_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let env : Env M 2 := ⟨Fin.cases w (fun _ => θ),fun _ => w⟩
  have read x D : φ.denote env x D ↔ SmallCover I w θ x D := readₛ smallCover_sat_l I Z.1 ..
  obtain_dep ⟨_,F,fn,pick⟩ := choose_graph C φ env read (fun _ h => cover_at C cm it.1 law h)
  refine assemble C hw ik cm km sub cf wd club mul fn ?_ (fun x D p => (pick x D p).2) ?_
  · intro j je x D p xj
    refine transLE C (pick x D p).1 (subset_le C ?_)
    rcases xj with h | e
    · exact (cm.1.mem (club.1.1 j je)).transitive x h
    exact e ▸ fun _ h => h
  intro X _ ot γ gm xg _ _ _
  obtain_dep ⟨r,rank⟩ := ot
  have eq : M.Equinumerous I X κ := ⟨r,rank.2.1⟩
  have large : ¬ M.CardinalLessOrEqual I X θ := fun h =>
    ZF.cardinal_not_le_member_l I Z ck tk (transLE C (equi_le C (eq.symm Z I)) h)
  obtain_dep ⟨a,ax,B,bx,ba,eb⟩ := first_piece C (cm.1.mem gm) it.1.1 xg large
  have ag := xg a ax
  obtain_dep ⟨D,_,p⟩ := fn.2.2 a (cm.1.transitive γ gm a ag)
  have cov := (pick a D p).2
  obtain_dep ⟨T,td,hit⟩ := cov.2 B ba (equi_le C (eb.symm Z I))
  exact ⟨a,ag,D,p,T,td,hit_mono C (cov.1 T td).2 bx hit⟩

theoremₛ above_of_meeting (law : MeetingLaw I) : AboveOmegaOne I := by
  intro w θ κ μ d hw next ck cm tk km cf wd
  have hnext : M.IsHartogsNumber I θ w := next
  have wt := (next.2 w (hw.isOrdinal k)).mpr (subset_le C (fun _ h => h))
  have it : M.IsInfiniteCardinal I w θ :=
    ⟨hnext.isCardinal Z I,subset_le C (next.1.transitive w wt)⟩
  exact global_law C w θ κ μ d hw it ck cm tk km cf wd
    (fun ρ _ cr tr => law w θ ρ hw next ⟨cr,tr w wt⟩)

end

/-- ZFC proves the full implication for arbitrary θ < κ < μ. -/
theoremₛ global_derives : Derives ZFC globalPrinciple := by
  apply Jensen.of_models (.zf .extensionality)
  intro M C
  exact (global_iff (ZFC.models_zf_l C)).mpr (global_law C)

theoremₛ meeting_above_derives : Derives ZFC (implication meeting aboveOmegaOne) := by
  apply Jensen.of_models (.zf .extensionality)
  intro M C
  rw [implication_iff,meeting_iff (ZFC.models_zf_l C),above_iff (ZFC.models_zf_l C)]
  exact above_of_meeting C

theoremₛ countable_above_derives :
    Derives ZFC (implication countableFormula aboveOmegaOne) := by
  apply Jensen.of_models (.zf .extensionality)
  intro M C
  rw [implication_iff,countable_iff (ZFC.models_zf_l C),above_iff (ZFC.models_zf_l C)]
  exact fun h => above_of_meeting C (meeting_of_countable C h)

theoremₛ inclusion_above_derives : Derives ZFC (implication inclusion aboveOmegaOne) := by
  apply Jensen.of_models (.zf .extensionality)
  intro M C
  rw [implication_iff,inclusion_iff_models (ZFC.models_zf_l C),above_iff (ZFC.models_zf_l C)]
  exact fun h => above_of_meeting C (meeting_of_countable C
    (countable_of_inclusion (ZFC.models_zf_l C) h))

theoremₛ above_derives : Derives noMeasurableTheory aboveOmegaOne := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro M h
  obtain_dep ⟨C,_⟩ := models_iff.mp h
  exact (implication_iff _ _).mp (FirstOrderSemantics.sound_l C meeting_above_derives)
    (FirstOrderSemantics.sound_l h meeting_derives)

theoremₛ above_failure_derives :
    Derives ZFC (implication (negated aboveOmegaOne) innerMeasurable) :=
  lowerBound above_derives

end InfinitaryCombinatorics.DoddJensen.Guessing
