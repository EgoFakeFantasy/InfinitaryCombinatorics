import InfinitaryCombinatorics.PCF.MixedHeightTop

/-!
# When the selected product itself has true cofinality
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

theorem ClubReservoir.fiber_proper (w : ClubReservoir E P)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) : (cutFiberIdeal P hd hu).IsProper := by
  have hp := w.proper hd hu
  rw [← cutFiberIdeal.site P hd hu] at hp
  exact fun hh => hp hh

theorem ClubReservoir.mixed_true (w : ClubReservoir E P)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (hc : ∀ ξ < μ, ∃ i, ξ < k i)
    (m : CutFiber P → ℕ) (τ : Cardinal.{u}) :
    let K₀ := cutFiberIdeal P hd h.uncountable
    HasTrueCofinality (frame (rowArray k) (K₀.fubini (selectedRowLaw m))) (length τ) ↔
      ∀ r ∈ hitHeights k μ K₀ m, topHeight μ r = τ := by
  intro K₀
  let U := K₀.fubini (selectedRowLaw m)
  have hw (x : CutFiber P) : (selectedRowLaw m x).IsUltrafilterDual :=
    (x.cut w.toClubPressure).ultra.pushforward _
  have hu : U.IsProper := fun hs =>
    (w.fiber_proper hd h.uncountable).not_eventually_of_forall_not
      (P := fun x => (selectedRowLaw m x).Small (fun _ => True)) (fun x => (hw x).1) hs
  have hp (t : Point δ × ℕ) : #(Point δ × ℕ) < rowArray k t :=
    h.pair_small.trans_lt ((h.large t.1).trans (base_lt_horizontalRow k t.2 t.1))
  rw [tcf_iff_on_extensions (rowArray_regular h.aleph) (U.eventually_of_forall hp) hu]
  constructor
  · rintro ht r ⟨Q,hQ,hr⟩
    exact unique_tcf _ hr (ht _ (hQ.1.fubini _ hw) (fubini_above hQ.2.1 _))
  intro hall V hV he
  obtain ⟨ν,_,ht⟩ := ultra_tcf_indexed (rowArray_regular h.aleph) hV
  have hs := (w.mixed_range h hd hc m ν).mp ⟨V,hV,he,ht⟩
  have hr (r : ULift.{u} ℕ) : (topHeight μ r).IsRegular := finStep_regular h.singular.aleph0_le _
  obtain ⟨r,hr',_⟩ := hs.lower hr
  rcases hs.point_or_erase hr r with hh | hh
  · exact (hh.2.symm.trans (hall r hr')) ▸ ht
  obtain ⟨s,hs',_⟩ := hh.lower hr
  exact (hs'.2 (topHeight.injective μ ((hall s hs'.1).trans (hall r hr').symm))).elim

end InfinitaryCombinatorics.PCF
