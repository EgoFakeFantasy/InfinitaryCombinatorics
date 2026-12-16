import InfinitaryCombinatorics.PCF.SpectralRouteCuts

/-!
# Uniform scheduling on one level

Even when a limit is singular, one whole cohort of that size can
be assigned. The sparse ordinal coding uses the separation of the
available vertex ranks, rather than a bound on the number of cohorts.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {X Y J : Type u} {b : X → Cardinal.{u}} {d : Y → Cardinal.{u}}
    {A B : Set Y} {θ : Cardinal.{u}}

/-- Each value assigned to a target is strictly approached from
below by available ranks, and it is nonzero. -/
def RouteLimits (b : X → Cardinal.{u}) (d : Y → Cardinal.{u}) : Prop :=
  ∀ y, 0 < d y ∧ ∀ ρ < d y, ∃ x, ρ < b x ∧ b x < d y

/-- Assign all requests at a given limit, allowing equality of
their number with the limit. -/
theorem RouteLimits.at_level (h : RouteLimits b d) (sep : SeparatedRanks b)
    (reg : ∀ x, (b x).IsRegular) (θ : Cardinal.{u})
    (width : #{y // d y = θ} ≤ θ) : RouteCuts b d {y | d y = θ} := by
  classical
  let A := {y | d y = θ}
  obtain ⟨e⟩ : Nonempty (↥A ↪ Point θ) := width.trans (mk_ord_toType _).ge
  let γ (y : A) := (Ordinal.ToType.mk.symm (e y)).val
  have sm (y : A) : (γ y).card < d y.val :=
    (lt_ord.mp (Ordinal.ToType.mk.symm (e y)).property).trans_eq y.property.symm
  choose r low cap using fun y : A => (h y.val).2 _ (sm y)
  let p (y) := if t : y ∈ A then b (r ⟨y,t⟩) else 0
  refine ⟨p,fun y hy => ?_,fun x => ?_⟩
  · change y ∈ A at hy
    simp only [p,dif_pos hy]
    exact cap ⟨y,hy⟩
  obtain ⟨ρ,lt,hi⟩ := sep _ (reg x)
  let D := {y | y ∈ A ∧ p y < b x}
  let v (z : D) : A := ⟨z.val,z.property.1⟩
  have hv (z : D) : (γ (v z)).card < ρ := by
    have t := z.property.2
    simp only [p,dif_pos z.property.1] at t
    exact (low (v z)).trans_le (hi _ t)
  let f (z : D) : Point ρ := Ordinal.ToType.mk ⟨γ (v z),lt_ord.mpr (hv z)⟩
  refine (mk_le_of_injective (f := f) ?_).trans_lt ((mk_ord_toType ρ).trans_lt lt)
  intro q z w
  have e₀ := Ordinal.ToType.mk.injective w
  have hγ := congrArg Subtype.val e₀
  have he := e.injective (Ordinal.ToType.mk.symm.injective (Subtype.ext hγ))
  exact Subtype.ext (congrArg (fun t : A => t.val) he)

end InfinitaryCombinatorics.PCF
