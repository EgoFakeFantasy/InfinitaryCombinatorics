import InfinitaryCombinatorics.PCF.TowerLocalAddresses

/-!
# Genuine uncountable width above the entire local successor block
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

/-- If a low row cannot be retained under joint thinning, its many
alternative readings occur at actual, strictly shifted, original
addresses. No membership of those addresses in the good club is used. -/
theorem RecurrentPrefixTower.ladder_width (q : RecurrentPrefixTower k μ G E Q T V b)
    (h : CutRowData k μ G C) (hd : DominantTrace k μ G E Q)
    (hi : i ∈ T) (hc : Q ⊆ C) (hx : X ⊆ Q)
    (hs : ∀ m l, v (s m) l = m) (hβ : β (s 0) = b i)
    (hU : CutLaw X i U) (hw : Order.cof (Iio i) = ℵ₀)
    (hM : ∀ n, U.Eventually (M n))
    (ht : ∀ n, HasTrueCofinality (frame (fun l => horizontalRow k (v n l) l) U)
      (length (β n))) :
    StationAgreement k μ X i M v β s ∨
      ∃ m, β (s m) < μ ∧
        ¬ (horizontalRow k m '' stationAddresses k X i M v β s m).Countable := by
  rcases hU.station_rows h hw hM ht s with hp | ⟨m,hm,hn⟩
  · exact Or.inl hp
  refine Or.inr ⟨m,hm,fun hh => hn (((countable_range (fun n => horizontalRow k n i)).union hh).mono ?_)⟩
  exact fun _ hv => q.lower_address h hd hi hc hx (hs m) hβ hm hv

theorem stationAddresses.bounded (hg : StrictMono k) (hb : β (s m) ≤ k t) :
    stationAddresses k X i M v β s m ⊆ Iio t := by
  intro j hj
  by_contra hn
  have he : t ≤ j := le_of_not_gt hn
  exact ((base_lt_horizontalRow k m j).trans hj.2.2.2.1).not_ge
    (hb.trans (hg.monotone he))

end InfinitaryCombinatorics.PCF
