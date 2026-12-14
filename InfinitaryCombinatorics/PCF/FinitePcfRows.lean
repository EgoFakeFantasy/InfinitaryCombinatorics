import InfinitaryCombinatorics.PCF.SizeReduction

/-!
# Finite spectral rows working simultaneously on all cuts

A transfer tool for Gitik–Schindler–Shelah (Sh:805, Theorem 2.6).
Instead of taking a finite list of generators in an elementary submodel,
use a single adaptive projection for all supports. A later cut can
discard different low parts of different rows. Without cuts, the maximum
of every subunion is preserved exactly.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X R : Type u} {a : I → Cardinal.{u}} {S : R → Set I}
  {b : X → Cardinal.{u}} {L : R → Set X} {δ τ : Cardinal.{u}}

/-- A finite list of spectral labels on each piece. Once a coordinate
has been assigned to a piece, the labels strictly below that coordinate
may be deleted without affecting the upper transfer. -/
structure FinitePcfRows (a : I → Cardinal.{u}) (S : R → Set I)
    (b : X → Cardinal.{u}) (L : R → Set X) : Prop where
  regular : ∀ x, (b x).IsRegular
  finite : ∀ r, (L r).Finite
  localLabel : ∀ r, ∀ x ∈ L r, OnSupport a (S r) (b x)
  transfer : ∀ D ⊆ ⋃ r, L r, ∀ (T : Set I) (θ : Cardinal.{u}), OnSupport a T θ →
    (∀ i ∈ T, ∃ r, i ∈ S r ∧ ∀ x ∈ L r, a i ≤ b x → x ∈ D) →
    ∃ ν ≥ θ, Possible (fun x : D => b x.val) ν

/-- A single finite readout of every row, with no size assumption
on the full spectrum. The separating regular δ is explicit. -/
theorem finite_pcf_rows [Nonempty I] (hr : ∀ i, (a i).IsRegular)
    (S : R → Set I) (hd : δ.IsRegular) (hu : ℵ₁ < δ) (hi : #I < δ)
    (ha : ∀ i, δ < a i) (hR : ℵ₀ ≤ #R) (hk : #R < δ) :
    ∃ (X : Type u) (b : X → Cardinal.{u}) (L : R → Set X), FinitePcfRows a S b L := by
  obtain ⟨X,b,L,hb,hL,h⟩ := simultaneous_size_reduction_on hr isRegular_aleph0
    S hd hu hi ha hR hk
  refine ⟨X,b,L,fun x => (hb x).1,fun r => lt_aleph0_iff_set_finite.mp (hL r).1,
    fun r x hx => (completeOn_aleph0_iff hr).mp ((hL r).2 x hx),?_⟩
  intro D hD T θ ht hc
  obtain ⟨ν,hν,hv⟩ := h D hD T ℵ₀ θ ((completeOn_aleph0_iff hr).mpr ht) hc
  exact ⟨ν,hν,hv.possible (fun _ => (hb _).1)⟩

/-- Every subunion has exactly the same spectral upper bounds as
the union of its finite rows. The statement includes the empty union. -/
theorem FinitePcfRows.upper_iff (h : FinitePcfRows a S b L)
    (hr : ∀ i, (a i).IsRegular) (hR : ℵ₀ ≤ #R) (ha : ∀ i, #R < a i) (U : Set R) :
    (∀ θ, OnSupport a (⋃ r ∈ U, S r) θ → θ ≤ τ) ↔
      ∀ ν, Possible (fun x : (⋃ r ∈ U, L r) => b x.val) ν → ν ≤ τ := by
  let D := ⋃ r ∈ U, L r
  have hD : D ⊆ ⋃ r, L r := iUnion₂_subset fun r _ => subset_iUnion L r
  constructor
  · intro H ν hv
    have hsize : #D ≤ #R := (mk_le_mk_of_subset hD).trans
      (union_size hR le_rfl fun r => (lt_aleph0_iff_set_finite.mpr (h.finite r)).le.trans hR)
    apply H
    apply (completeOn_aleph0_iff hr).mp
    apply CompleteOn.compose (b := fun x : D => b x.val) hr (fun i => hsize.trans_lt (ha i)) _
      ((completePossible_aleph0_iff (fun x : D => h.regular x.val)).mpr hv)
    intro x
    obtain ⟨r,hrU,hx⟩ := mem_iUnion₂.mp x.property
    exact (completeOn_aleph0_iff hr).mpr
      ((h.localLabel r _ hx).mono (fun _ hy => mem_iUnion₂.mpr ⟨r,hrU,hy⟩))
  · intro H θ ht
    obtain ⟨ν,hν,hv⟩ := h.transfer D hD _ θ ht (fun i hi => by
      obtain ⟨r,hrU,hri⟩ := mem_iUnion₂.mp hi
      exact ⟨r,hri,fun _ hx _ => mem_iUnion₂.mpr ⟨r,hrU,hx⟩⟩)
    exact hν.trans (H ν hv)

end InfinitaryCombinatorics.PCF
