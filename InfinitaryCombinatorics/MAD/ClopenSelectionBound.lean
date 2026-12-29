import InfinitaryCombinatorics.MAD.SelectionCoverBound
import InfinitaryCombinatorics.MAD.VietorisFI

/-!
# The least size of a dense clopen family missing a point of ω*

The family may overlap. Taking shadows of complements turns a centered
family with no infinite pseudointersection into a witness of size at most 𝔭.
The closed selection bound shows that the minimum is exactly 𝔭.
-/

namespace InfinitaryCombinatorics.FreeUltra
open Set Cardinal Invariants

variable {F : Set (Set FreeUltra)}

/-- For open sets the selection condition expresses density of their union.
The selected set of integers can be taken inside the original set. -/
theorem dense_sUnion_iff_selection (op : ∀ U ∈ F, IsOpen U) :
    Dense (⋃₀ F) ↔
      ∀ s : Set ℕ, s.Infinite → ∃ U ∈ F, ∃ t ⊆ s, t.Infinite ∧ shadow t ⊆ U := by
  constructor
  · intro hd s hs
    obtain ⟨p,hp,mem⟩ := dense_iff_inter_open.mp hd _ (clopen s).2 (nonempty_iff.mpr hs)
    obtain ⟨U,hu,hpu⟩ := mem_sUnion.mp mem
    obtain ⟨a,ha,sub⟩ := local_basis (op U hu) hpu
    refine ⟨U,hu,s ∩ a,inter_subset_left,?_,?_⟩
    · exact infinite (p := p) (A := s ∩ a) ((p.val : Filter ℕ).inter_sets hp ha)
    have inc : s ∩ a ⊆ a := inter_subset_right
    exact (shadow_subset.mpr (almostSubset_of_subset inc)).trans sub
  intro pick
  apply dense_iff_inter_open.mpr
  rintro V hv ⟨p,hp⟩
  obtain ⟨s,hs,sub⟩ := local_basis hv hp
  obtain ⟨U,hu,t,inc,inf,inside⟩ := pick s (infinite (p := p) hs)
  obtain ⟨q,hq⟩ := nonempty_iff.mpr inf
  exact ⟨q,sub (shadow_subset.mpr (almostSubset_of_subset inc) hq),
    mem_sUnion.mpr ⟨U,hu,inside hq⟩⟩

/-- A family of clopen sets whose union is dense and misses a point. -/
def ClopenSelection (F : Set (Set FreeUltra)) : Prop :=
  (∀ U ∈ F, IsClopen U) ∧ Dense (⋃₀ F) ∧ ∃ p : FreeUltra, ∀ U ∈ F, p ∉ U

theorem ClopenSelection.pick (h : ClopenSelection F) (s : Set ℕ) (hs : s.Infinite) :
    ∃ U ∈ F, ∃ t ⊆ s, t.Infinite ∧ shadow t ⊆ U :=
  (dense_sUnion_iff_selection (F := F) fun U hu => (h.1 U hu).2).mp h.2.1 s hs

theorem ClopenSelection.lower (h : ClopenSelection F) : pseudoIntersectionNumber ≤ #F := by
  obtain ⟨p,hp⟩ := h.2.2
  refine pseudoIntersectionNumber_le_of_missed_point (F := fun U : F => U.val)
    (fun U => (h.1 U.val U.property).1) ?_ ⟨p,fun U => hp U.val U.property⟩
  intro s hs
  obtain ⟨U,hu,hit⟩ := h.pick s hs
  exact ⟨⟨U,hu⟩,hit⟩

/-- A free ultrafilter extending the centered family misses every shadow
of a complement. Failure of a pseudointersection gives the selections. -/
theorem clopenSelection_of_pseudoWitness {A : Set (Set ℕ)} (h : PseudoWitness A) :
    ClopenSelection ((fun a : Set ℕ => shadow (aᶜ)) '' A) := by
  let f (a : Set ℕ) := shadow (aᶜ)
  have hc : ∀ U ∈ f '' A, IsClopen U := by
    rintro _ ⟨a,_,rfl⟩
    exact clopen (aᶜ)
  refine ⟨hc,(dense_sUnion_iff_selection (F := f '' A) fun U hu => (hc U hu).2).mpr ?_,?_⟩
  · intro s hs
    have ex : ∃ a ∈ A, (s \ a).Infinite := by
      by_contra bad
      exact h.2 ⟨s,hs,fun a ha => not_infinite.mp fun inf => bad ⟨a,ha,inf⟩⟩
    obtain ⟨a,ha,inf⟩ := ex
    have sub : s \ a ⊆ aᶜ := fun _ hx => hx.2
    exact ⟨f a,mem_image_of_mem f ha,s \ a,sdiff_subset,inf,
      shadow_subset.mpr (almostSubset_of_subset sub)⟩
  obtain ⟨p,hp,all⟩ := centered_free_extension h.1
  refine ⟨⟨p,hp⟩,?_⟩
  rintro _ ⟨a,ha,rfl⟩ mem
  exact Ultrafilter.compl_mem_iff_notMem.mp (show aᶜ ∈ p from mem) (all a ha)

theorem clopenSelection_attained :
    ∃ F, ClopenSelection F ∧ #F = pseudoIntersectionNumber := by
  obtain ⟨A,ha,_⟩ := pseudo_of_splitting R0.splitting_univ
  obtain ⟨B,hb,sz⟩ := minimumSize_attained (P := PseudoWitness) ⟨A,ha⟩
  have h := clopenSelection_of_pseudoWitness hb
  exact ⟨_,h,le_antisymm (mk_image_le.trans sz.le) h.lower⟩

theorem minimumSize_clopenSelection : minimumSize ClopenSelection = pseudoIntersectionNumber := by
  obtain ⟨F,hf,sz⟩ := clopenSelection_attained
  obtain ⟨G,hg,eq⟩ := minimumSize_attained (P := ClopenSelection) ⟨F,hf⟩
  exact le_antisymm ((minimumSize_le hf).trans sz.le) (hg.lower.trans eq.le)

end InfinitaryCombinatorics.FreeUltra
