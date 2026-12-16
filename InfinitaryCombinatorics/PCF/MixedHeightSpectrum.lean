import InfinitaryCombinatorics.PCF.TopHeightCodes

/-!
# Exact spectrum of a mixed law via the finite heights hit over all slices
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

theorem ClubReservoir.mixed_range (w : ClubReservoir E P)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (hc : ∀ ξ < μ, ∃ i, ξ < k i)
    (m : CutFiber P → ℕ) (τ : Cardinal.{u}) :
    let K₀ := cutFiberIdeal P hd h.uncountable
    τ ∈ ReadingSet (rowArray k) (K₀.fubini (selectedRowLaw m)) ↔
      OnSupport (topHeight μ) (hitHeights k μ K₀ m) τ := by
  intro K₀
  let T := FixedHeightLaw K₀ m
  let W (Q : T) := Q.val.fubini (selectedRowLaw m)
  have hh (Q : T) := Q.property
  have hu (Q : T) : (W Q).IsUltrafilterDual :=
    (hh Q).1.fubini _ fun x => (x.cut w.toClubPressure).ultra.pushforward _
  have hc' (Q : T) : ∃ r : ULift.{u} ℕ,
      HasTrueCofinality (frame (rowArray k) (W Q)) (length (topHeight μ r)) := by
    obtain ⟨n,hn⟩ := (hh Q).2.2
    obtain ⟨r,_,ht⟩ := w.fixed_band h hd hc (hh Q).1 (hh Q).2.1 hn
    exact ⟨ULift.up r,ht⟩
  choose g hg using hc'
  have hi : #(ULift.{u} ℕ) = ℵ₀ := by simp only [mk_uLift,mk_nat,lift_aleph0]
  have hp (t : Point δ × ℕ) : δ < rowArray k t :=
    (h.large t.1).trans (base_lt_horizontalRow k t.2 t.1)
  have hs : (Ideal.emptyOnly T).fubini W = K₀.fubini (selectedRowLaw m) :=
    congrArg (fun U => U.fubini (selectedRowLaw m))
      (cutFiberIdeal.by_height P hd h.uncountable m)
  have hr := uniform_image (τ := τ) (π := g) (W := W) (b := topHeight μ)
    (rowArray_regular h.aleph) (fun t => h.pair_small.trans_lt (hp t))
    (fun t => hi.trans_lt (h.uncountable.trans (hp t)))
    (fun r => finStep_regular h.singular.aleph0_le r.down)
    (fun r => hi.trans_lt (h.singular.aleph0_le.trans_lt (lt_finStep_succ μ r.down)))
    hu hg
  rw [hs,hitHeights.codes (m := m) (k := k) (μ := μ) hg] at hr
  exact hr

end InfinitaryCombinatorics.PCF
