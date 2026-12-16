import InfinitaryCombinatorics.PCF.TriangleTests

/-!
# Moving-height negatives on one triangular carrier
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

theorem CutRowData.triangle_terminal (h : CutRowData k μ G C)
    (hd : δ.IsRegular) (a : ℕ) (E : Set (Point δ)) (b : Point δ → Cardinal.{u})
    (hb : ∀ i, b i ≤ omegaStep (omegaStep (k i))) :
    (clubTriangle (HighContact k E a) hd h.uncountable).Eventually fun x =>
      (x.2,0) ∉ G (b x.1) := by
  apply clubTriangle.eventually
  rintro i U ⟨hU,_,τ,ht,hg,_⟩
  exact h.negative hU.ultra ht ((hb i).trans_lt hg)

theorem CutRowData.triangle_pure (h : CutRowData k μ G C)
    (hd : δ.IsRegular) (E : Set (Point δ)) (r : Point δ → ℕ)
    (hr : ∀ i, a ≤ r i) (b : Point δ → Cardinal.{u})
    (hb : ∀ i, b i < finStep (omegaStep (k i)) (r i+1)) :
    (clubTriangle (HighContact k E a) hd h.uncountable).Eventually fun x =>
      (x.2,r x.1+1) ∉ G (b x.1) := by
  apply clubTriangle.eventually
  rintro i U ⟨hU,_,τ,_,_,hh⟩
  obtain ⟨ν,_,ht,hg⟩ := hh (r i) (hr i)
  exact h.negative (n := r i+1) hU.ultra ht ((hb i).trans_le hg)

end InfinitaryCombinatorics.PCF
