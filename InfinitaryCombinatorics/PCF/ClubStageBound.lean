import InfinitaryCombinatorics.PCF.ClubStageExact

/-!
# At the first positive stage all extending outer ultrafilters give the true successor
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}
  {s : ℕ → Point δ → Cardinal.{u}}
  {W : ℕ → Point δ → Set (Ideal (Point δ))} {f : ℕ → Cardinal.{u}}

theorem ClubScoreTower.first_true (w : ClubScoreTower k E P s W)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (hm : μ.IsSingular)
    (he : ∀ ξ < μ, ∃ i, ξ < k i) :
    HasTrueCofinality (frame (s 1) (pressureIdeal (W 2) hd h.uncountable))
      (length (Order.succ μ)) := by
  have hr := (w.scores 1).regular
  apply tcf_of_all_extensions hr (w.scores 1).prog
    ((w.pressure 2).proper hd h.uncountable)
  intro U hU hle
  obtain ⟨V,f,_,hf,_,hh⟩ := w.finite_band h hd hm he (n := 1) hU hle
  obtain ⟨r,hr,heq⟩ := hh 0 (by decide)
  have hx : f 1 = Order.succ μ := by
    have h₀ : r = 0 := Nat.eq_zero_of_le_zero hr
    subst r
    exact heq
  exact hx ▸ hf 1 le_rfl

end InfinitaryCombinatorics.PCF
