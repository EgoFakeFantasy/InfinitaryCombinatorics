import InfinitaryCombinatorics.PCF.CountableTowerLadders

/-!
# Pin down the particular terminal reading or obtain uncountably many below it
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

/-- Failure of exactness for just the terminal gives real width
inside this one address gap, not merely width in some other row. -/
theorem RecurrentPrefixTower.exact_or_gap_width
    (q : RecurrentPrefixTower k μ G E Q T V b)
    (h : CutRowData k μ G C) (hd : DominantTrace k μ G E Q)
    (hi : i ∈ T) (hc : Q ⊆ C) (hx : X ⊆ Q)
    (hs : ∀ l, v 0 l = 0) (hβ : β 0 = b i)
    (hU : CutLaw X i U) (hw : Order.cof (Iio i) = ℵ₀)
    (hM : ∀ n, U.Eventually (M n))
    (ht : ∀ n, HasTrueCofinality (frame (fun l => horizontalRow k (v n l) l) U)
      (length (β n))) :
    (∃ e c, StationRowLadder k X i M v e c ∧ c ≤ β ∧ c 0 = b i) ∨
      (¬ (horizontalRow k 0 '' stationAddresses k X i M v β id 0).Countable) ∧
        ∀ t ∈ T, i < t → stationAddresses k X i M v β id 0 ⊆ Iio t := by
  rcases hU.station_width h hw hM ht {0} with he | ⟨n,hn,hu⟩
  · obtain ⟨e,c,p,hc',hv⟩ := he
    exact Or.inl ⟨e,c,p,hc',(hv 0 rfl).trans hβ⟩
  have hn' : n = 0 := hn
  subst n
  have hb : β 0 < μ := hβ.trans_lt (q.table.active i (q.active hi)).below
  refine Or.inr ⟨fun hh => hu (((countable_range (fun n => horizontalRow k n i)).union hh).mono ?_),
    fun t ht' hl => stationAddresses.bounded h.strict
      (hβ.trans_le (q.interleaved _ hi _ ht' hl).le)⟩
  exact fun _ hz => q.lower_address (s := id) (m := 0) h hd hi hc hx hs hβ hb hz

end InfinitaryCombinatorics.PCF
