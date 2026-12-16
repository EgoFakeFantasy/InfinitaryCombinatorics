import InfinitaryCombinatorics.PCF.LocalRowWitness

/-!
# A single local club for every row including the terminal row
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
def cutSlice (C : Set (Point δ)) (i : Point δ) (D : Set (Iio i)) : Set (Point δ) :=
  {j ∈ C | ∃ h : j < i, (⟨j,h⟩ : Iio i) ∈ D}

structure FrozenTrace (k : Point δ → Cardinal.{u}) (G : Cardinal.{u} → Set (Point δ × ℕ))
    (C : Set (Point δ)) (i : Point δ) (D : Set (Iio i)) : Prop where
  uncountable : ℵ₀ < Order.cof (Iio i)
  club : IsClub D
  read : ∀ j ∈ cutSlice C i D, ∀ n : ℕ, (j,n) ∈ G (horizontalRow k n i)

theorem CutRowData.local_club (h : CutRowData k μ G C) (hi : ℵ₀ < Order.cof (Iio i)) :
    ∃ D : Set (Iio i), FrozenTrace k G C i D := by
  have one (n : ℕ) : ∃ L : Set (Iio i), IsClub L ∧
      ∀ j ∈ L, j.val ∈ C → (j.val,n) ∈ G (horizontalRow k n i) := by
    let Y := {j ∈ C | (j,n) ∉ G (horizontalRow k n i)}
    have hn : ¬ ReflectsAt Y i := by
      intro href
      obtain ⟨U,hU,ht⟩ := h.realize hi (fun _ hj => hj.1) href n
      have he := ((h.system.readout_iff (rowArray_regular h.aleph)
        (rowArray_progressive h.aleph h.size) (PeakReadings.point_size h.aleph h.size)
        hU.ultra.1 (fun j => (j,n))).mp ht).1
      exact hU.ultra.1.not_eventually_of_forall_not
        (fun _ hj => hj.1.1.2 hj.2) (U.eventually_and hU.sites he)
    obtain ⟨L,hL,hnot⟩ := (not_stationary_iff_exists_club_avoids _).mp hn
    exact ⟨L,hL,fun j hj hj' => Classical.byContradiction fun h' => hnot j hj ⟨hj',h'⟩⟩
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Iio i)) := by
    simpa only [mk_nat,lift_aleph0] using
      (Cardinal.lift_lt.mpr hi : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} (Order.cof (Iio i)))
  choose L hL hl using one
  refine ⟨⋂ n, L n,hi,IsClub.iInter hi.ne' hω hL,?_⟩
  rintro j ⟨hc,hj,hD⟩ n
  exact hl n ⟨j,hj⟩ (mem_iInter.mp hD n) hc

end InfinitaryCombinatorics.PCF
