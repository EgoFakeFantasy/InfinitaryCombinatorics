import InfinitaryCombinatorics.PCF.ClubStageMarginal

/-!
# The finite ordinal window holds for every extension of this very normal stage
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

theorem ClubScoreTower.finite_band (w : ClubScoreTower k E P s W)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (hm : μ.IsSingular)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hU : U.IsUltrafilterDual) (hj : (pressureIdeal (W (n+1)) hd h.uncountable).Le U) :
    ∃ V f, GlobalScoreLaw k E V f ∧
      (∀ m ≤ n, HasTrueCofinality (frame (s m) U) (length (f m))) ∧
      μ < f 0 ∧ ∀ m < n, ∃ r ≤ m, f (m+1) = finStep μ (r+1) := by
  obtain ⟨V,f,hV,hf⟩ := w.finite_source h hd hU hj
  exact ⟨V,f,hV,fun m hm => hf m (Nat.lt_succ_of_le hm),hV.above h hm he 0,
    fun m _ => hV.finite h hd hm he m⟩

end InfinitaryCombinatorics.PCF
