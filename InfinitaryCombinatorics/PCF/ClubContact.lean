import InfinitaryCombinatorics.PCF.ClubNormalCut

/-!
# Contact with all high finite rows at a countable-cofinality cut
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

def HighContact (k : Point δ → Cardinal.{u}) (E : Set (Point δ)) (a : ℕ) (i : Point δ) :
    Set (Ideal (Point δ)) :=
  {U | CutLaw E i U ∧ Order.cof (Iio i) = ℵ₀ ∧ ∃ τ, FullRowsOn k U i a τ}

theorem CutRowData.reading (h : CutRowData k μ G C) (n : ℕ) :
    ClubReading (horizontalRow k n) := by
  refine ⟨fun j => rowArray_regular h.aleph (j,n),fun j => (h.size j).trans ?_⟩
  cases n with
  | zero => exact (lt_omegaStep _).trans (Order.lt_succ _)
  | succ n => exact lt_finStep_succ _ _

theorem LawCluster.has_law (h : LawCluster 𝒜 U) : 𝒜.Nonempty := by
  by_contra hn
  exact h.ultra.1 (h.small _ fun V hV => (hn ⟨V,hV⟩).elim)

theorem HighContact.mono (h : a ≤ n) : HighContact k E a i ⊆ HighContact k E n i := by
  rintro U ⟨hu,hcf,τ,ht,hb,hh⟩
  exact ⟨hu,hcf,τ,ht,hb,fun _ hm => hh _ (h.trans hm)⟩

end InfinitaryCombinatorics.PCF
