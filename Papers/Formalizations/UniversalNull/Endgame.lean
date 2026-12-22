import Formalizations.UniversalNull.FinalTests
import Formalizations.UniversalNull.EscapeTransfer
import Formalizations.UniversalNull.SampleChart

/-! Assemble the shortened tests in a single model. A continuous
sampler needs only a modulus in each direction. A single family of
functions is tested against rows of width n. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.Forcing.Boolean
open InfinitaryCombinatorics.CountableSupport.Values
variable {M : Structure.{1}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => pairing Z
local_alias "card" => M.CardinalLessOrEqual pairs

local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P a k c A : M.Domain}

theoremₛ escape_of_old (hw : M.IsOmega w) (size : card A a)
    (old : Samples.OldEscape_d pairs A w) : Escape_d pairs w a := by
  obtainₛ h,fh,id := ⟪n ∈ w ↦ j ∈ w | j = n⟫ using pairs
  refine ⟨h,⟨fh,?_⟩,A,size,old.1,?_⟩
  · intro m hm
    obtain_dep ⟨l,suc,hl⟩ := hw.1.2 m hm
    refine ⟨l,hl,?_⟩
    intro n hn late
    refine ⟨n,hn,(id n n).mpr ⟨hn,rfl⟩,?_⟩
    rcases (hw.isOrdinal kp).compare_eq_l Z.1 hm hn with e | lt | gt
    · exact (late (e ▸ suc.predecessor_mem)).elim
    · exact lt
    exact (late ((suc n).mpr (.inl gt))).elim
  intro s sl
  have lim : Samples.RowLimit_d pairs s w := by
    intro n hn
    obtain_dep ⟨l,_,nl,X,_,le,read⟩ := sl.2 n hn
    have eq := ((id n l).mp nl).2
    subst l
    exact ⟨X,le,fun i hi => (read i hi).mpr⟩
  obtain_dep ⟨g,hg,miss⟩ := old.2 s lim
  exact ⟨g,hg,fun caught => caught miss⟩

section
variable (I : kpair_convention_l.Interpretation M)
set_predicate SampleHits_d / sampleHits_m (w P k) in M using I :=
  ⟪∀ X, X ⊆ P → ¬ Formula.satisfies_cardinalLessOrEqual_iff(X,k) →
    ∃ Y f, Y ⊆ X ∧ Formula.satisfies_cardinalLessOrEqual_iff(Y,k) ∧
      Formula.satisfies_isFunctionFromTo_iff(f,P,P) ∧ RandomInput.uniform_sat_l(w,f) ∧
      RandomInput.separates_sat_l(w,f) ∧ ∃ j ∈ w, ∀ O, CantorMass.open_sat_l(w,P,O) →
        CantorMass.light_sat_l(w,P,j,O) → ∃ y ∈ P, y ∉ O ∧ ∃ x ∈ Y, entry_sat_l(y,x,f)⟫

set_predicate Endgame_d / endgame_m () bound in M using I :=
  ⟪∃ w P a k c A, window_sat_l(w,P,a,k,c) ∧ trace_sat_l(w,P,a,k) ∧
    SampleHits_d(w,P,k) ∧ belowDom_sat_l(w,k) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(A,a) ∧
    (∀ g ∈ A, Formula.satisfies_isFunctionFromTo_iff(g,w,w)) ∧
    ∀ s, (∀ n ∈ w, ∃ X, Formula.satisfies_cardinalLessOrEqual_iff(X,n) ∧
      ∀ i ∈ w, entry_sat_l(n,i,s) → i ∈ X) →
      ∃ g ∈ A, ∀ l ∈ w, ∃ n ∈ w, n ∉ l ∧ ∃ i ∈ w,
        entry_sat_l(n,i,g) ∧ ¬ entry_sat_l(n,i,s)⟫
end

theoremₛ sample_of_hits (hw : M.IsOmega w) (py : M.IsPowerSetOf P w)
    (hits : SampleHits_d pairs w P k) : Sample_d pairs w P k := by
  intro X sub big
  obtain_dep ⟨Y,f,yx,small,ff,uf,sep,miss⟩ := hits X sub big
  exact ⟨Y,P,f,yx,small,RandomInput.separating_chart Z hw py ff uf sep,miss⟩

theoremₛ endgame_tests (h : Endgame_d pairs) : Configuration_d pairs := by
  obtain_dep ⟨w,P,a,k,c,A,win,trace,hits,dom,size,old⟩ := h
  exact (final_tests_iff Z).mp ⟨w,P,a,k,c,win,trace,sample_of_hits Z win.1 win.2.1 hits,
    escape_of_old Z win.1 size old,dom⟩

def endgame : Sentence := ⟨endgame_m,endgame_m_freeClosed⟩

def endgameStep : Sentence :=
  ⟨forcingStep_m endgame configuration,forcingStep_m_freeClosed _ _⟩

theoremₛ derives_endgameStep : Derives ZFC endgameStep := by
  apply lift_calculation endgame configuration
  intro N z η h
  exact (configuration_sat_l (pairing z) z.1 η).mpr
    (endgame_tests z ((endgame_sat_l (pairing z) z.1 η).mp h))

end InfinitaryCombinatorics.Formalizations.UniversalNull
