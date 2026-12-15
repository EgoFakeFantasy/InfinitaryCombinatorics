import InfinitaryCombinatorics.PCF.ForwardClub

/-!
# An uncountably cofinal cut supplies a bounded high-row test

The extracted set need only be cofinal, not large for the original
ultrafilter. A uniform bound for the original law is not required.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k a : Point δ → Cardinal.{u}}
  {i q : Point δ} {C X T Y : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ)}

theorem cofinal_bounded_test (hx : i ∈ StrictLimitPoints X) (hs : X ⊆ Iio i)
    (hcf : Order.cof (Iio i) ≠ ℵ₀) (g : Point δ → ℕ) :
    ∃ m, i ∈ StrictLimitPoints {j ∈ X | g j ≤ m} := by
  by_contra hn
  apply hcf
  apply cutWindow.cof (strict_cut_proper hx) hx (g := g)
  intro m
  by_contra hd
  apply hn
  refine ⟨m,hx.1,?_⟩
  intro t ht
  by_contra h
  exact hd ⟨t,ht,fun j hj ht' hl => h ⟨j,⟨hj,le_of_not_gt hl⟩,ht',hs hj⟩⟩


/-- Make a site-dependent threshold uniform on a cofinal
subfamily of the original sites. The subfamily is not asserted
to belong to the input ultrafilter. -/
theorem CutLaw.bound_fibre (h : CutLaw C i U) (hi : ∃ t, t < i)
    (hcf : Order.cof (Iio i) ≠ ℵ₀) {P : Point δ → ℕ → Prop}
    (he : U.Eventually fun j => ∃ d, ∀ n ≥ d, P j n) :
    ∃ X ⊆ C ∩ Iio i, i ∈ StrictLimitPoints X ∧ ∃ d, ∀ n ≥ d, ∀ j ∈ X, P j n := by
  classical
  let Z := {j ∈ C ∩ Iio i | ∃ d, ∀ n ≥ d, P j n}
  have hz : i ∈ StrictLimitPoints Z := h.accumulates hi (U.eventually_and h.sites he)
  have hsel (j : Point δ) : ∃ d, j ∈ Z → ∀ n ≥ d, P j n := by
    by_cases hm : j ∈ Z
    · exact ⟨hm.2.choose,fun _ => hm.2.choose_spec⟩
    exact ⟨0,fun hj => (hm hj).elim⟩
  choose g hg using hsel
  obtain ⟨m,hm⟩ := cofinal_bounded_test hz (fun _ hj => hj.1.2) hcf g
  exact ⟨_,fun _ hj => hj.1.1,hm,m,fun n hn j hj => hg j hj.1 n (hj.2.trans hn)⟩

end InfinitaryCombinatorics.PCF
