import InfinitaryCombinatorics.PCF.OrderedSlotIndices

/-!
# A common ordered interval for the selected exact bounds
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

open OrdinalProduct
variable {I : Type u} {J : Ideal I} {A : I → Cardinal.{u}} {τ : Cardinal.{u}}
  {s : Point τ → Section A} {g : ℕ → I → Ordinal.{u}} {z : ℕ → Point τ}

/-- These are bounds for the cuts themselves, not only for their
cofinalities. The upper endpoint is a genuine term of the same scale. -/
theorem RowScale.cut_steps (p : RowScale J s) (F : Section A) {x : Point τ}
    (hx : J.Eventually fun i => F i < s x i) (hi : StrictMono z)
    (hz : ∀ r, x < z r) (hc : ∀ r, ScaleCut J s (z r) (g r)) (r : ℕ) :
    J.Eventually fun l => sectionOrd F l < g r l ∧
      g r l ≤ ordinalRows s (z r) l ∧ g r l < g (r+1) l := by
  letI : Nonempty (Iio (z r)) := ⟨⟨x,hz r⟩⟩
  have hl := (hc r).1 ⟨x,hz r⟩
  have hu := (ExactUpper.least (hc r)).2 (ordinalRows s (z r))
    fun y => p.ord_inc y.property
  have hh := (hc (r+1)).1 ⟨z r,hi (Nat.lt_succ_self r)⟩
  apply J.eventually_mono (J.eventually_and (J.eventually_and hx hl)
    (J.eventually_and hu hh))
  rintro l ⟨⟨hF,hg⟩,hs,ht⟩
  have h : sectionOrd F l < ordinalRows s x l :=
    Ordinal.ToType.mk.symm.strictMono hF
  exact ⟨h.trans hg,hs,hs.trans_lt ht⟩

end InfinitaryCombinatorics.PCF
