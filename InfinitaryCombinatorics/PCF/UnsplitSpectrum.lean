import InfinitaryCombinatorics.PCF.Localization
import InfinitaryCombinatorics.PCF.InnerLabels

/-!
# Clopen spectral cuts of a progressive family

Two spectra of restrictions need not be disjoint. If their intersection
is nonempty, the small-support maximum argument of Abraham–Magidor,
*Cardinal Arithmetic*, §6, gives it a maximum. Only the *short* composition
rule is used to put this maximum in both spectra; the intersection itself
is not assumed progressive.

This permits a finite-descent refinement of each generator that splits
no spectral fibre. This is a necessary step towards simultaneous nesting,
not a replacement for that conclusion.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u v
variable {I : Type u} {a : I → Cardinal.{u}} {S T : Set I} {τ ν : Cardinal.{u}}

/-- A spectral fibre cannot be represented on both sides of the cut.
There is no restriction to labels realized by actual coordinates. -/
def UnsplitSpectrum (a : I → Cardinal.{u}) (S : Set I) : Prop :=
  ∀ ν, OnSupport a S ν → ¬ OnSupport a Sᶜ ν

/-- A common spectral label can be taken largest, even for a whole
family of supports. No common witnessing ultrafilter is asserted. -/
theorem common_spectral_maximum {X : Type v} [Nonempty X] (A : X → Set I)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hne : ∃ τ, ∀ x, OnSupport a (A x) τ) :
    ∃ ν, IsGreatest {τ | ∀ x, OnSupport a (A x) τ} ν := by
  classical
  let x₀ := Classical.arbitrary X
  let Y := {τ | ∀ x, OnSupport a (A x) τ}
  have poss (ρ) (h : ρ ∈ Y) : Possible a ρ := by
    obtain ⟨U,hu,_,ht⟩ := h x₀
    exact ⟨((possible_restrict_iff hr (A x₀)).mpr (h x₀)).1,U,hu,ht⟩
  obtain ⟨τ,hτ⟩ := hne
  cases finite_or_infinite I with
  | inl hf =>
    have hY : Y.Finite :=
      (finite_range a).subset fun ρ h => (finite_possible_iff a hr _).mp (poss ρ h)
    obtain ⟨ρ,hρ,hmax⟩ := Set.exists_max_image Y id hY ⟨τ,hτ⟩
    exact ⟨ρ,hρ,fun η hη => hmax η hη⟩
  | inr hi =>
    obtain ⟨b,_,hb,_⟩ := progressive_enumeration hr hp
    let Z := {z | b z ∈ Y}
    have hZ : Z.Nonempty := by
      obtain ⟨z,hz⟩ := (hb τ).mp (poss τ hτ)
      exact ⟨z,show b z ∈ Y from hz.symm ▸ (show τ ∈ Y from hτ)⟩
    have hpos z := (hb (b z)).mpr (mem_range_self z)
    obtain ⟨ν,hν,hmax⟩ := smallOn_maximum (aleph0_le_mk I) le_rfl hr hp hpos hZ
    refine ⟨ν,fun x => ?_,fun ρ hρ => ?_⟩
    · obtain ⟨T,hT,hc,ht⟩ := hν
      apply (possible_restrict_iff hr (A x)).mp
      exact possible_of_possible (fun i : A x => hr i.val)
        (fun i => hc.trans_lt (hp i.val))
        (fun t : T => (possible_restrict_iff hr (A x)).mpr
          ((show b t.val ∈ Y from hT t.property) x))
        ((possible_restrict_iff (fun z => (hpos z).1) T).mpr ht)
    obtain ⟨z,rfl⟩ := (hb ρ).mp (poss ρ hρ)
    apply hmax
    have hk : #({z} : Set (Set I)) ≤ #I := by
      rw [mk_singleton]
      exact one_lt_aleph0.le.trans (aleph0_le_mk I)
    exact ⟨{z},singleton_subset_iff.mpr hρ,hk,
      (completeOn_aleph0_iff fun z => (hpos z).1).mp
        (CompleteOn.coordinate (fun z => (hpos z).1) (mem_singleton z))⟩

theorem split_spectral_maximum (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (h : ¬ UnsplitSpectrum a S) :
    ∃ ν, IsGreatest {τ | OnSupport a S τ ∧ OnSupport a Sᶜ τ} ν := by
  unfold UnsplitSpectrum at h
  push Not at h
  let A (x : Bool) := if x then S else Sᶜ
  have both (τ) : (∀ x, OnSupport a (A x) τ) ↔ OnSupport a S τ ∧ OnSupport a Sᶜ τ := by
    constructor
    · exact fun h => ⟨h true,h false⟩
    · rintro ⟨hl,hr⟩ (_|_)
      · exact hr
      · exact hl
  obtain ⟨τ,hτ⟩ := h
  obtain ⟨ν,hν,hm⟩ := common_spectral_maximum A hr hp ⟨τ,(both τ).mpr hτ⟩
  exact ⟨ν,(both ν).mp hν,fun ρ hρ => hm ((both ρ).mpr hρ)⟩

theorem UnsplitSpectrum.closed (h : UnsplitSpectrum a S)
    (hr : ∀ i, (a i).IsRegular) : pcfClosure a S = S := by
  refine Subset.antisymm (fun i hi => by
    by_contra hn
    exact h _ hi (subset_pcfClosure hr Sᶜ hn)) (subset_pcfClosure hr S)

/-- Removing a generator erases its label completely. -/
theorem Generates.not_on_compl (hg : Generates a τ T)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) :
    ¬ OnSupport a Tᶜ τ := by
  intro hs
  apply (support_test hr hp hg).mp hs
  exact (belowIdeal a _).subset_small (belowIdeal a _).empty_small
    fun _ hi => hi.1 hi.2

/-- Splitting at a label strictly above the removed generator can
only come from an existing split. -/
theorem Generates.split_above (hg : Generates a τ T)
    (hlt : τ < ν)
    (h : OnSupport a (S \ T) ν ∧ OnSupport a (S \ T)ᶜ ν) :
    OnSupport a S ν ∧ OnSupport a Sᶜ ν := by
  obtain ⟨hl,U,hu,hn,ht⟩ := h
  refine ⟨hl.mono diff_subset,U,hu,fun h' => hn ?_,ht⟩
  apply U.subset_small (U.union_small h'
    (positive_threshold a hu ht (Order.succ_le_of_lt hlt) T.Mem hg.small))
  exact fun _ hi => or_iff_not_imp_right.mpr fun hnT hS => hi ⟨hS,hnT⟩

end InfinitaryCombinatorics.PCF
