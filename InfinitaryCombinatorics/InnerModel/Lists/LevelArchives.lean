import InfinitaryCombinatorics.InnerModel.CoreAlternatives
import InfinitaryCombinatorics.InnerModel.Lists.Late
import YesMetaZFC.SetTheory.Ideal.ClubLimits
import YesMetaZFC.SetTheory.CollectionChoice

/-! # A single hierarchy of small tables for all late traces

Every cut of a short club at γ is already in the γ-th level. At
uncountable cofinality, there is a limit level strictly between its
appearance and γ, as high above the cut as needed. We keep the same
sequence of levels for all γ and do not require that a cut at β
belong to the β-th level.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}}


section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Numbered / numbered_m (χ μ Y) in M using I :=
  ⟪∀ b ∈ μ, ∃ f ∈ Y, Formula.satisfies_isInjectionFromTo_iff(f,b,χ)⟫

set_predicate LevelClubs / levelClubs_m (χ μ A) in M using I :=
  ⟪(∀ b ∈ μ, ∀ X, Ja_value_d(A,b,X) → Formula.satisfies_cardinalLessOrEqual_iff(X,χ)) ∧
    ∃ Γ, Oc_club_d(μ,Γ) ∧ ∀ γ ∈ Γ, ∃ U C, Ja_value_d(A,γ,U) ∧ ShortClub(χ,γ,C) ∧
      ∀ ξ ∈ γ, ∃ E ∈ U, ∀ x, x ∈ E ↔ x ∈ C ∧ x ∈ ξ⟫

end

section
variable (p : M.Models KP)
local_alias "I" => kp_pair_l p

set_predicate BoundedLevelLaw / boundedLevelLaw_m () in M using p, I, p.1 :=
  ⟪∀ w χ μ, Formula.satisfies_isOmega_iff(w) → w ∈ χ →
    Formula.satisfies_isCardinal_iff(χ) → hartogs_sat_l(μ,χ) →
    ∀ i ∈ μ, ∀ A Y, BinaryOn(A,i) → Ja_value_d(A,μ,Y) → Numbered(χ,μ,Y) →
      LevelClubs(χ,μ,A)⟫

end

def boundedLevels : Sentence := ⟨boundedLevelLaw_m,boundedLevelLaw_m_freeClosed⟩

theoremₛ boundedLevels_iff (Z : M.Models ZF) :
    M.SatisfiesSentence boundedLevels ↔ BoundedLevelLaw (ZF.modelsKP Z) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed boundedLevels f).symm.trans
    (boundedLevelLaw_sat_l (ZF.modelsKP Z) (⟨Fin.elim0,f⟩ : Env M 0))

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {w A χ μ ν : M.Domain}

theoremₛ level_table (A μ : M.Domain) :
    ∃ R F, M.IsSetFunctionFromTo I F μ R ∧
      ∀ b P, M.PairMember I b P F → Ja_value_d A b P := by
  let φ : BinarySchema 1 := ⟨closedₛ ja_value_m (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 1 := ⟨fun _ => A,fun _ => A⟩
  have sat b P : φ.denote ρ b P ↔ Ja_value_d A b P := readₛ ja_value_sat_l ..
  obtain_dep ⟨R,F,ff,read⟩ := ZFC.collect_choice_l I C φ ρ μ (by
    intro x _
    obtain_dep ⟨X,h⟩ := ja_value_exists_l K A x
    exact ⟨X,(sat x X).mpr h⟩)
  exact ⟨R,F,ff,fun b P bp => (sat b P).mp (read b P bp)⟩

/-- An arbitrary cofinality index strictly above ω is allowed. -/
theoremₛ LevelClubs.late (h : LevelClubs I χ μ A) (hw : M.IsOmega w)
    (wn : M.mem w ν) (mo : M.IsOrdinal μ) : LateLaw I χ μ ν := by
  obtain_dep ⟨size,Γ,club,hit⟩ := h
  obtain_dep ⟨R,F,ff,read⟩ := level_table C A μ
  refine ⟨Γ,F,club,?_,?_⟩
  · intro b bm _
    obtain_dep ⟨P,_,bp⟩ := ff.2.2 b bm
    exact ⟨P,bp,size b bm P (read b P bp)⟩
  intro γ gg cf
  obtain_dep ⟨U,B,lu,short,cuts⟩ := hit γ gg
  obtain_dep ⟨_,seq⟩ := cf.hasCofinalSequence
  have lim := seq.isLimitOrdinal
  refine ⟨B,short,?_⟩
  intro β βg _
  obtain_dep ⟨E,eu,cut⟩ := cuts β βg
  obtain_dep ⟨b,bg',X,lx,ex⟩ := (ja_limit_l K lim lu E).mp eu
  obtain_dep ⟨q,qg,bq⟩ := lim.2.2 b bg'
  obtain_dep ⟨r,rg,br,qr⟩ : ∃ r, M.mem r γ ∧ M.mem β r ∧ M.mem b r := by
    rcases KP.ordinal_trichotomy_l k (lim.1.mem βg) (lim.1.mem bg') with eq | lt | gt
    · exact ⟨q,qg,eq.symm ▸ bq,bq⟩
    · exact ⟨q,qg,(lim.1.mem qg).transitive b bq β lt,bq⟩
    · obtain_dep ⟨r,rg,br⟩ := lim.2.2 β βg
      exact ⟨r,rg,br,(lim.1.mem rg).transitive β br b gt⟩
  have self := oc_self_club_l lim
  obtain_dep ⟨δ,dg,rd,acc,_⟩ := oc_common_acc_l I Z hw wn cf self.1.1 self.1.1 self.2 self.2 rg
  have od := (mo.mem (club.1.1 γ gg)).mem dg
  refine ⟨δ,dg,od.transitive β (od.transitive r rd β br),acc.limit_l od,?_⟩
  intro P dp
  have inc := od.transitive b (od.transitive r rd b qr)
  exact ⟨E,ja_value_mono_l K inc lx (read δ P dp) _ ex,cut⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
