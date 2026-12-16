import InfinitaryCombinatorics.PCF.CompositeRowLaw

/-!
# One pointwise gate for the genuine marginal and all composable terminal laws
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
  {d : ℕ} {X Y : Set (Point δ)} {l : Point δ} {r : I → Point δ × ℕ}
  {P R : Finset Cardinal.{u}} {x : Point δ} {z : Point δ → ℕ}
/-- No thinning or replacement of V. The stronger quantifiers over laws
cost a height that can depend on the input site. A uniform height was
obtained on a merely cofinal stripe, not on a set in all of these laws. -/
theorem RecurrentPrefixTower.common_raw_laws
    (q : RecurrentPrefixTower k μ G E Q T V b) (h : CutRowData k μ G C)
    (hq : Q ⊆ E) (hi : i ∈ T) (hh : horizontalRow k 0 i < b i)
    (hr : ∀ γ ∈ R, γ < b i) :
    ∃ (P : Finset Cardinal.{u}) (x : Point δ) (Y : Set (Point δ)) (z : Point δ → ℕ),
      R ⊆ P ∧ (∀ γ ∈ P, γ < b i) ∧ x < i ∧ RawRowCarrier k G Q P x Y z ∧
      FullCarrierAt k b T Y z P i V ∧
      (∀ j ∈ relaySites k μ G E Q, x < j → CutLaw Y j (V j)) ∧
      ∀ (D : Set (Iio i)), FrozenTrace k G C i D →
        ∀ j ∈ T ∩ cutSlice C i D, x < j → FullCarrierAt k b T Y z P j V := by
  have a := q.table.active i (q.active hi)
  obtain ⟨P,x,Y,z,hsub,hlo,hp,hx,p⟩ := h.common_test a.cut a.value hh hr
  refine ⟨P,x,Y,z,hsub,hlo,hx,p,p.active q h hq hi hx hp,
    fun j hj hl => p.later h hq (q.table.active _ hj) hl,?_⟩
  intro D f j hj hl
  exact p.active q h hq hj.1 hl (f.transfer_screen h hp (Or.inr hj.2))

end InfinitaryCombinatorics.PCF
