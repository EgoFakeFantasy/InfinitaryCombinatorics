import InfinitaryCombinatorics.PCF.AddressBook

/-!
# Each active score is a real address or a specified top label
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}

def RowAddress (n : ℕ) (z : AddressBook δ) : Prop :=
  (∃ j, z = .inl (j,n)) ∨ ∃ r ≤ n, z = .inr (ULift.up r)

theorem TracePlateau.address (q : TracePlateau k μ G E d) (h : CutRowData k μ G C)
    (hc : V.IsUltrafilterDual) (he : V.Eventually E)
    (ht : HasTrueCofinality (frame (horizontalRow k (n+1)) V) (length τ))
    (hu : τ ≤ finStep μ (n+1)) :
    ∃ z : AddressBook δ, RowAddress n z ∧ addressValue k μ z = τ := by
  rcases lt_or_ge τ μ with hl|hl
  · obtain ⟨j,hj⟩ := q.rows n τ hl ⟨V,hc,fun h' =>
      (hc.small_iff_not_eventually _).mp h' he,ht⟩
    exact ⟨.inl (j,n),Or.inl ⟨j,rfl⟩,hj⟩
  have hr := true_length_regular (h.reading (n+1)).regular hc.1 ht
  have hh : μ < τ := lt_of_le_of_ne hl fun eq => h.singular.not_isRegular (eq.symm ▸ hr)
  obtain ⟨r,hr⟩ := mem_finStep_interval hh hu
  exact ⟨.inr (ULift.up r.val),Or.inr ⟨r.val,Nat.le_of_lt_succ r.isLt,rfl⟩,hr.symm⟩

end InfinitaryCombinatorics.PCF
