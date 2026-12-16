import InfinitaryCombinatorics.PCF.PrescribedStation

/-!
# Joint lower-label tests on a single actual Fréchet ladder
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

universe u₀
variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {J : Type u₀}

/-- Every selected coordinate is bounded above by its actual value on U;
the specified countable sets of strictly lower values are all avoided. -/
theorem CutLaw.station_cap (hU : CutLaw X i U) (h : CutRowData k μ G C)
    (hi : Order.cof (Iio i) = ℵ₀) (hM : ∀ n, U.Eventually (M n))
    (ht : ∀ n, HasTrueCofinality (frame (fun l => horizontalRow k (v n l) l) U)
      (length (β n))) {B : ℕ → Set Cardinal.{u}}
    (hc : ∀ n, (B n).Countable) (hl : ∀ n, ∀ ν ∈ B n, ν < β n) :
    ∃ e c, StationRowLadder k X i M v e c ∧ c ≤ β ∧ ∀ n, c n ∉ B n := by
  let r (n : ℕ) (l : Point δ) := (l,v n l)
  letI : ∀ n, Countable (B n) := fun n => (hc n).to_subtype
  let W : ℕ ⊕ (Σ n, B n) → Point δ → Prop :=
    Sum.elim (fun n l => r n l ∈ G (β n)) (fun t l => r t.1 l ∉ G t.2.val)
  have hu (n : ℕ) := (h.system.readout_iff (rowArray_regular h.aleph)
    (rowArray_progressive h.aleph h.size) (PeakReadings.point_size h.aleph h.size)
    hU.ultra.1 (r n)).mp (ht n)
  have hw : ∀ t, U.Eventually (W t) := by
    rintro (n|⟨n,ν,hν⟩)
    · exact (hu n).1
    exact (hu n).2 ν (hl n ν hν)
  obtain ⟨e,c,p,hp⟩ := hU.prescribed_station h hi hM v W hw
  let K := (Ideal.finiteSet ℕ).pushforward e
  have hk : K.IsProper := Ideal.finiteSet_isProper.pushforward _
  have hv (n : ℕ) := (h.system.readout_iff (rowArray_regular h.aleph)
    (rowArray_progressive h.aleph h.size) (PeakReadings.point_size h.aleph h.size)
    hk (r n)).mp (p.actual n)
  refine ⟨e,c,p,fun n => le_of_not_gt fun hlt => ?_,fun n hn => ?_⟩
  · exact hk.not_eventually_of_forall_not (fun _ hh => hh.2 hh.1)
      (K.eventually_and (hp (.inl n)) ((hv n).2 (β n) hlt))
  exact hk.not_eventually_of_forall_not (fun _ hh => hh.2 hh.1)
    (K.eventually_and (hv n).1 (hp (.inr ⟨n,c n,hn⟩)))

end InfinitaryCombinatorics.PCF
