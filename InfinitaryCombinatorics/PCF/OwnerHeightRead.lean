import InfinitaryCombinatorics.PCF.GapOwnerTransfer

/-!
# Same-law order from the full original row table
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C S E : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d : ℕ}
  {V : Point δ → Ideal (Point δ)} {q y : Point δ → Point δ}
  {r : Point δ → ℕ} {i j : Point δ}

theorem OrderedGap.owner_compare (w : OrderedGap k μ G C E d y q V)
    (ha : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hG : JechSystem (rowArray k) G) (he : J.Eventually E)
    (hu : U.IsProper) (hle : (J.fubini V).Le U)
    (ht : HasTrueCofinality (frame (fun j => horizontalRow k (r j) j)
      (U.pushforward q)) (length ν))
    (hh : HasTrueCofinality (frame (fun l => horizontalRow k (r (q l)) l) U)
      (length τ)) : min ν μ ≤ τ := by
  by_contra! h
  have hi (p : Point δ × ℕ) : #(Point δ) < rowArray k p :=
    (hp p.1).trans (base_lt_horizontalRow k p.2 p.1)
  have hm := ((hG.readout_iff (rowArray_regular ha) (rowArray_progressive ha hp)
    hi hu (fun l => (l,r (q l)))).mp hh).1
  have hn := w.raw_lower ha hp hw hG he hu hle ht (lt_min_iff.mp h).2 (lt_min_iff.mp h).1
  exact hu.not_eventually_of_forall_not (fun _ hl => hl.2 hl.1) (U.eventually_and hm hn)

/-- The new stations stay in the original source set below the
same cut, miss every owner, and move strictly to the right. -/
theorem OrderedGap.stations (w : OrderedGap k μ G C E d y q V)
    (hi : i ∈ StrictLimitPoints E) (he : J.Eventually (E ∩ Iio i : Set (Point δ)))
    (hle : (J.fubini V).Le U) :
    U.Eventually fun l => q l ∈ E ∧ q l < l ∧ l < i ∧ l ∈ C ∧ l ∉ E := by
  apply hle
  apply (Ideal.fubini_eventually_iff J V _).mpr
  apply J.eventually_mono he
  intro j hj
  obtain ⟨t,ht,hjt,hti⟩ := hi.2 _ hj.2
  have hy := ((w.next j).2.2 t ht hjt).trans_lt hti
  apply (V j).eventually_mono (w.inside hj.1)
  intro l hl
  rw [hl.2.2.2.1]
  exact ⟨hj.1,hl.2.1,hl.2.2.1.trans hy,hl.1,hl.2.2.2.2⟩

end InfinitaryCombinatorics.PCF
