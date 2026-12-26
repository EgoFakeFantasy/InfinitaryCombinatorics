import InfinitaryCombinatorics.InnerModel.Lists.RegularCuts
import InfinitaryCombinatorics.InnerModel.CoverSentence

/-! # Strict height comparison for a terminal iterate

The height is the ordinal indexing the predicate level at the same
regular comparison point. Neither a well-founded ground model nor an
abstract comparison or condensation principle is assumed.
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

/-- An injection downwards or a surjection upwards, with both
endpoints specified. -/
set_predicate Numbers / numbers_m (χ b f) in M using I :=
  ⟪Formula.satisfies_isInjectionFromTo_iff(f,b,χ) ∨
    (Formula.satisfies_isFunctionFromTo_iff(f,χ,b) ∧
     Formula.satisfies_isSurjectiveOnto_iff(f,χ,b))⟫

set_predicate Unnumbered / unnumbered_m (Y d) in M using I :=
  ⟪∀ χ ∈ d, ∀ b, d ⊆ b → ∀ f ∈ Y, ¬ Numbers(χ,b,f)⟫

set_predicate HigherNumberings / higherNumberings_m (F a d) in M using I :=
  ⟪∀ χ ∈ d, ∀ b, d ⊆ b → ∀ t B, Formula.satisfies_isOrdinal_iff(t) →
    Ja_value_d(F,t,B) → ∀ f ∈ B, Numbers(χ,b,f) → a ∈ t⟫

end

section
variable (p : M.Models KP)
local_alias "I" => kp_pair_l p

set_predicate TerminalComparison / terminalComparison_m (μ d Y) in M using p.1,I :=
  ⟪d ∈ μ ∧ Unnumbered(Y,d) ∧
    (∃ D, Oc_club_d(μ,D) ∧ ∀ β ∈ D, RegularCut(Y,β)) ∧
    ∀ F, Oc_club_filter_d(μ,F) →
      ∃ a, Formula.satisfies_isOrdinal_iff(a) ∧ Ja_value_d(F,a,Y) ∧ HigherNumberings(F,a,d)⟫

set_predicate TerminalLaw / terminalLaw_m () in M using p,p.1,I :=
  ⟪∀ w μ d X U Y W, Formula.satisfies_isOmega_iff(w) → w ∈ μ →
    Formula.satisfies_isRegularCardinal_iff(μ) → U ⊆ X → Dj_iterate_d(d,X,U,μ,μ,Y,W) →
      TerminalComparison(μ,d,Y)⟫

end

def terminalComparison : Sentence := ⟨terminalLaw_m,terminalLaw_m_freeClosed⟩

theoremₛ terminalComparison_iff (Z : M.Models ZF) :
    M.SatisfiesSentence terminalComparison ↔ TerminalLaw (ZF.modelsKP Z) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed terminalComparison f).symm.trans
    (terminalLaw_sat_l (ZF.modelsKP Z) (⟨Fin.elim0,f⟩ : Env M 0))

variable {d e j Y F a : M.Domain}

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

theoremₛ Displacement.unnumbered (h : Displacement k Y d e j)
    (od : M.IsOrdinal d) : Unnumbered I Y d := by
  intro χ cd b db f fy num
  rcases num with inj | ⟨fn,onto⟩
  · exact h.no_injection Z od cd db fy inj
  · exact h.no_surjection Z od cd db fy fn onto

theoremₛ Unnumbered.higher (miss : Unnumbered I Y d)
    (oa : M.IsOrdinal a) (ly : Ja_value_d F a Y) : HigherNumberings I F a d := by
  intro χ cd b db t B ot lb f fb num
  have no (ta : M.MemberSubset t a) := miss χ cd b db f (ja_value_mono_l K₀ ta lb ly f fb) num
  rcases KP.ordinal_trichotomy_l k oa ot with eq | lt | gt
  · exact (no (eq ▸ fun _ h => h)).elim
  · exact lt
  · exact (no (oa.transitive _ gt)).elim

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

theoremₛ terminal_law : TerminalLaw k := by
  intro w μ d X U Y W hw wm reg ux run
  obtain_dep ⟨od,dm,e,j,move⟩ := move_root Z hw wm reg ux run
  obtain_dep ⟨_,_,_,_,s,_⟩ := run.shift_l Z hw wm reg ux
  have miss := move.unnumbered Z od
  refine ⟨dm,miss,regular_cuts C hw wm reg s,?_⟩
  intro F club
  obtain ⟨_,seq⟩ := reg.hasCofinalSequence
  obtain_dep ⟨_,a,oa,ly⟩ := run.club_level_l Z hw wm reg seq.isLimitOrdinal club
  exact ⟨a,oa,ly,miss.higher Z oa ly⟩

theoremₛ terminalComparison_derives : Derives ZFC terminalComparison := by
  apply Jensen.of_models (.zf .extensionality)
  intro N h
  exact (terminalComparison_iff (ZFC.models_zf_l h)).mpr (terminal_law h)

end InfinitaryCombinatorics.DoddJensen.Guessing
