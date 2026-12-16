import InfinitaryCombinatorics.PCF.GapTerminalLaw

/-!
# Saturating the frozen club by the same global set of sites
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
structure GapTrace (k : Point δ → Cardinal.{u}) (G : Cardinal.{u} → Set (Point δ × ℕ))
    (C S : Set (Point δ)) (i : Point δ) (D : Set (Iio i)) : Prop extends FrozenTrace k G C i D where
  saturated : ∀ j ∈ D, Order.cof (Iio j.val) = ℵ₀ → j.val ∈ S

theorem GapTrace.reflects (p : GapTrace k G C S i D) (hs : S ⊆ C) :
    ReflectsAt (S ∩ cutSlice C i D) i := by
  apply stationary_mono _
    (stationary_inter_isClub p.uncountable.ne' (countable_stations_reflect p.uncountable) p.club)
  intro j hj
  have h := p.saturated j hj.2 hj.1
  exact ⟨h,hs h,j.property,hj.2⟩

theorem RecurrentPrefixTower.gap_trace (q : RecurrentPrefixTower k μ G E Q T V b)
    (h : CutRowData k μ G C) (hA : IsClub A) (hs : A ⊆ StrictLimitPoints T)
    (hi : ℵ₀ < Order.cof (Iio i)) (ht : i ∈ T)
    (ha : i ∈ StrictLimitPoints A) (hm : b i ∉ range (horizontalRow k 0)) :
    ∃ D : Set (Iio i), GapTrace k G C (highCountableSites k b A) i D := by
  obtain ⟨L,f⟩ := h.local_club hi
  obtain ⟨P,hP,hp⟩ := q.missed_reflection h.uncountable h.size h.strict h.continuous hi ht hm
  have hD := f.club.inter hi.ne' (hP.inter hi.ne' (initial_club_at_accumulation hA ha))
  refine ⟨_,⟨hi,hD,?_⟩,?_⟩
  · rintro j ⟨hc,hj,hjl,_,_⟩ n
    exact f.read j ⟨hc,hj,hjl⟩ n
  intro j hj hco
  have hb := strictLimitPoints_subset_of_dirSupClosed q.club.dirSupClosed (hs hj.2.2)
  exact ⟨hj.2.2,hco,(hp j hj.2.1 hb).1⟩

end InfinitaryCombinatorics.PCF
