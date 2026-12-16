import InfinitaryCombinatorics.PCF.StationaryWidth

/-!
# All actual low fixed-row readings on one ladder at every countable tower cut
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

/-- In particular at ambient length ω₁, keep every low fixed-row
reading, not just a globally minimal missing one. All additional mixed
products get true values, not necessarily their original values. -/
theorem RecurrentPrefixTower.omega_one_ladder (q : RecurrentPrefixTower k μ G E Q T V b)
    (h : CutRowData k μ G C) (hd : DominantTrace k μ G E Q)
    (hi : i ∈ T) (hc : Q ⊆ C) (hx : X ⊆ Q)
    (hs : ∀ m l, v (s m) l = m) (hβ : β (s 0) = b i)
    (hU : CutLaw X i U) (hw : Order.cof (Iio i) = ℵ₀)
    (hM : ∀ n, U.Eventually (M n))
    (ht : ∀ n, HasTrueCofinality (frame (fun l => horizontalRow k (v n l) l) U)
      (length (β n))) (hδ : δ = Order.succ ℵ₀) (he : ∀ ξ < μ, ∃ t, ξ < k t) :
    StationAgreement k μ X i M v β s := by
  apply (q.ladder_width h hd hi hc hx hs hβ hU hw hM ht).resolve_right
  rintro ⟨m,hm,hn⟩
  obtain ⟨t,ht⟩ := he _ hm
  have htc : (Iio t).Countable := le_aleph0_iff_set_countable.mp
    (Order.le_of_lt_succ ((initial_small t).trans_eq hδ))
  exact hn ((htc.mono (stationAddresses.bounded h.strict ht.le)).image _)

/-- The terminal is among the retained readings, even when other
coordinates of β are not below μ. -/
theorem StationAgreement.terminal (p : StationAgreement k μ X i M v β s)
    (hs : ∀ l, v (s 0) l = 0) (hb : β (s 0) < μ) :
    ∃ e c, StationRowLadder k X i M v e c ∧
      HasTrueCofinality (frame (horizontalRow k 0) ((Ideal.finiteSet ℕ).pushforward e))
        (length (β (s 0))) := by
  obtain ⟨e,c,p,_,he⟩ := p
  have ha : (fun l => horizontalRow k (v (s 0) l) l) = horizontalRow k 0 := by
    funext l
    rw [hs]
  have ht := p.actual (s 0)
  rw [ha,he _ hb] at ht
  exact ⟨e,c,p,ht⟩

end InfinitaryCombinatorics.PCF
