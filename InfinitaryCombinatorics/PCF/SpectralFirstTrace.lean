import InfinitaryCombinatorics.PCF.SpectralBuckets
import InfinitaryCombinatorics.PCF.StrongSpectrum
import InfinitaryCombinatorics.PCF.SmoothTails

/-!
# The first prefix supporting an external label
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {μ ν : Cardinal.{u}}

/-- The label occurs on the strict prefix at μ but on no bounded part.
In particular every ultrafilter at this label avoids those bounded parts,
even if it is not concentrated below μ. -/
def FirstTrace (a : I → Cardinal.{u}) (μ ν : Cardinal.{u}) : Prop :=
  μ < ν ∧ OnSupport a {i | a i < μ} ν ∧
    ∀ θ < μ, ¬ OnSupport a {i | a i ≤ θ} ν

theorem FirstTrace.possible (h : FirstTrace a μ ν)
    (hr : ∀ i, (a i).IsRegular) : Possible a ν := by
  obtain ⟨U,hu,_,ht⟩ := h.2.1
  obtain ⟨θ,hθ,hc⟩ := ultra_tcf_indexed hr hu
  obtain rfl := unique_tcf _ ht hc
  exact ⟨hθ,U,hu,ht⟩

/-- Unlike a choice made separately for each witnessing ideal, this least
cut is taken over all the representations of the same label. -/
theorem Possible.first_trace (h : Possible a ν)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (hn : ν ∉ range a) :
    ∃ χ, FactorLimit a χ ∧ FirstTrace a χ ν := by
  classical
  obtain ⟨G,hG⟩ := progressive_generator hr hp h
  let D := {θ | OnSupport a {i | a i ≤ θ} ν}
  have hv : ν ∈ D := by
    obtain ⟨_,U,hu,ht⟩ := h
    exact ⟨U,hu,fun e => ultra_generator hr hp hG hu ht
      (U.subset_small e fun _ hi => hG.le hr hi),ht⟩
  obtain ⟨χ,hχ,minimal⟩ := Cardinal.lt_wf.has_min D ⟨ν,hv⟩
  have le := le_of_not_gt (minimal _ hv)
  have ev : OnSupport a {j | a j < χ} ν := by
    obtain ⟨U,hu,pos,ht⟩ := hχ
    by_cases ex : χ ∈ range a
    · have hlt : χ < ν := lt_of_le_of_ne le (fun e => hn (e ▸ ex))
      have sm : U.Small (· ∈ {j | a j = χ}) := by
        apply positive_threshold a hu ht le_rfl
        exact finite_values_small hr hp (finite_singleton χ)
          (fun _ hj => (mem_singleton_iff.mp hj).trans_lt hlt)
      exact ⟨U,hu,fun z => pos (U.subset_small (U.union_small z sm) fun _ w =>
        (show _ ≤ χ from w).lt_or_eq),ht⟩
    exact ⟨U,hu,fun z => pos (U.subset_small z fun j w =>
      lt_of_le_of_ne w (fun e => ex ⟨j,e⟩)),ht⟩
  have hlim : FactorLimit a χ := by
    have po : 0 < χ := by
      obtain ⟨U,_,pos,_⟩ := ev
      exact lt_of_not_ge fun hz => pos (U.subset_small U.empty_small fun _ w =>
        (zero_le.not_gt ((show _ < χ from w).trans_le hz)).elim)
    refine ⟨po,fun θ lt => ?_⟩
    by_contra! fail
    exact minimal θ (ev.mono fun j w => le_of_not_gt fun t => (fail j t).not_gt w) lt
  have lt : χ < ν := lt_of_le_of_ne le (by
    rintro rfl
    exact (hlim.singular hr hp).2 h.1.cof_ord)
  exact ⟨χ,hlim,lt,ev,fun θ hθ p => minimal θ p hθ⟩

end InfinitaryCombinatorics.PCF
