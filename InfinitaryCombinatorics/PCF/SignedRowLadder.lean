import InfinitaryCombinatorics.PCF.SharedCutFamily

/-!
# Simultaneous Fréchet minima and the signs of countably many original-site tests
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U K : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}

theorem signed_row_ladder (h : CutRowData k μ G C)
    (hi : i ∈ StrictLimitPoints X) (hc : Order.cof (Iio i) = ℵ₀)
    (P : ℕ × ℕ → Point δ → Prop) :
    ∃ e b, ∃ z : ℕ × ℕ → Prop, StationRowLadder k X i (fun _ _ => True) (fun n _ => n) e b ∧
      ∀ t, ((Ideal.finiteSet ℕ).pushforward e).Eventually fun l => (P t l ↔ z t) := by
  obtain ⟨V,hV⟩ := prefix_cut_exists hi
  let z t := V.Eventually (P t)
  have hsign (t) : V.Eventually fun l => (P t l ↔ z t) := by
    rcases hV.ultra.eventually_or_eventually_not (P t) with he|he
    · exact V.eventually_mono he fun _ hl => iff_of_true hl he
    have hn : ¬ z t := fun hz => hV.ultra.1.not_eventually_of_forall_not
      (fun _ hx => hx.1 hx.2) (V.eventually_and he hz)
    exact V.eventually_mono he fun _ hl => iff_of_false hl hn
  obtain ⟨e,b,w,hw⟩ := hV.prescribed_station h hc (M := fun _ _ => True)
    (fun _ => V.eventually_of_forall fun _ => trivial) (fun n _ => n)
    (fun t l => P t l ↔ z t) hsign
  exact ⟨e,b,z,w,hw⟩

theorem StationRowLadder.all_size
    (w : StationRowLadder k X i (fun _ _ => True) (fun n _ => n) e b)
    (h : CutRowData k μ G C) (n : ℕ) :
    (b n).IsRegular ∧ δ < b n := by
  obtain ⟨V,hV,hv⟩ := w.read (n := n) (m := n) (fun _ => rfl)
  have hr (l) : (horizontalRow k n l).IsRegular := rowArray_regular h.aleph (l,n)
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) hV.strict_limit)
  exact ⟨true_length_regular hr hV.ultra.1 hv,(h.large i).trans
    (hV.lower h.continuous h.strict hl
      (h.continuous.singular h.strict hl h.uncountable (h.large i))
      hr (base_lt_horizontalRow k n) hv)⟩

end InfinitaryCombinatorics.PCF
