import InfinitaryCombinatorics.PCF.SumLawCongruence

/-!
# The full intersection of the fixed-height laws on the outer fiber domain
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}

theorem cutFiberIdeal.by_height (P : Point δ → Set (Ideal (Point δ)))
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (m : CutFiber P → ℕ) :
    let K₀ := cutFiberIdeal P hd hu
    (Ideal.emptyOnly (FixedHeightLaw K₀ m)).fubini Subtype.val = K₀ := by
  intro K₀
  refine Ideal.ext fun S => ?_
  constructor
  · intro hl
    have hh (n : ℕ) : K₀.Small (fun x => S x ∧ m x = n) := by
      by_contra hn
      obtain ⟨U,hU,he⟩ := fixedHeight_pos hn
      exact (hU.1.small_iff_not_eventually S).mp (not_not.mp (hl ⟨U,hU⟩)) he
    have ht (n : ℕ) : K₀.Eventually (fun x => ¬ (S x ∧ m x = n)) :=
      K₀.subset_small (hh n) (fun _ hx => not_not.mp hx)
    obtain ⟨D,hD,h⟩ := cutFiberIdeal.list P hd hu _ ht
    exact ⟨D,hD,fun x hx hs => h x hx (m x) ⟨hs,rfl⟩⟩
  intro hs
  exact (Ideal.emptyOnly _).eventually_of_forall fun U => U.property.2.1 _ hs

end InfinitaryCombinatorics.PCF
