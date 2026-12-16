import InfinitaryCombinatorics.PCF.SpectralCreditDemand

/-!
# Paying by overlap rather than by row size

A test may have an arbitrarily large upper spectrum, as long as its
overlaps with the other large demands are uniformly smaller than μ.
Only the number of demands, not the size of their union, is charged
at the inclusive bound μ. This argument also works for singular μ.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {μ ν θ : Cardinal.{u}} {G : X → Set I} {Λ : Set Cardinal.{u}}

/-- A family of at most μ sets of labels admits pairwise disjoint
credits modulo fewer than μ omissions per set if each individual set
has a uniform bound below μ on its overlaps. -/
theorem disjoint_spectral_credits (hμ : ℵ₀ ≤ μ)
    (D : Set Cardinal.{u}) (size : #D ≤ lift.{u+1} μ)
    (A : Cardinal.{u} → Set Cardinal.{u})
    (links : ∀ ν ∈ D, ∃ χ < μ, ∀ ρ ∈ D, ρ ≠ ν →
      #↥(A ν ∩ A ρ : Set _) ≤ lift.{u+1} χ) :
    ∃ C, FiniteCredits C ∧ ∀ ν ∈ D, #↥(A ν \ C ν : Set _) < lift.{u+1} μ := by
  classical
  obtain ⟨e⟩ := (show Nonempty (D ↪ Point (lift.{u+1} μ)) from
    size.trans_eq (mk_ord_toType _).symm)
  let L (d : D) := {p : D | e p < e d}
  let C (ν : Cardinal.{u}) := {x | x ∈ A ν ∧
    ∃ h : ν ∈ D, ∀ p ∈ L ⟨ν,h⟩, x ∉ A p.val}
  have finite : FiniteCredits C := by
    intro x
    apply Set.Subsingleton.finite
    intro ν h ρ g
    obtain ⟨hx,hn,f⟩ := h
    obtain ⟨hy,hr,t⟩ := g
    rcases lt_trichotomy (e ⟨ν,hn⟩) (e ⟨ρ,hr⟩) with l|q|r
    · exact (t ⟨ν,hn⟩ l hx).elim
    · exact congrArg Subtype.val (e.injective q)
    exact (f ⟨ρ,hr⟩ r hy).elim
  refine ⟨C,finite,?_⟩
  intro ν h
  let d : D := ⟨ν,h⟩
  obtain ⟨χ,small,bound⟩ := links ν h
  let B (p : L d) := A ν ∩ A p.val.val
  have sub : A ν \ C ν ⊆ ⋃ p, B p := by
    intro x hx
    by_contra hn
    exact hx.2 ⟨hx.1,h,fun p hp he => hn
      (mem_iUnion.mpr ⟨⟨p,hp⟩,hx.1,he⟩)⟩
  have sizeL : #(L d) < lift.{u+1} μ := by
    let f (p : L d) : Iio (e d) := ⟨e p.val,p.property⟩
    exact (mk_le_of_injective (f := f) (fun _ _ h =>
      Subtype.ext (e.injective (congrArg Subtype.val h)))).trans_lt (initial_small _)
  have hω : ℵ₀ ≤ lift.{u+1} μ := by simpa only [lift_aleph0] using lift_le.{u+1}.mpr hμ
  have cap (p : L d) : #(B p) ≤ lift.{u+1} χ := by
    apply bound _ p.val.property
    intro eq
    have pe : p.val = d := Subtype.ext eq
    exact (show e p.val < e d from p.property).ne (congrArg e pe)
  apply (mk_le_mk_of_subset sub).trans_lt
  apply mk_iUnion_le_sum_mk.trans_lt
  exact (sum_le_sum _ (fun _ : L d => lift.{u+1} χ) cap).trans_lt
    ((sum_const' _ _).trans_lt (mul_lt_of_lt hω sizeL (lift_lt.mpr small)))

end InfinitaryCombinatorics.PCF
