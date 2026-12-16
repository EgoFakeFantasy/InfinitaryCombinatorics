import InfinitaryCombinatorics.PCF.FiberAddressTable

/-!
# The receiving base of a late local reading is beyond the whole finite block
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

theorem AddressTable.late (q : AddressTable k μ D p') (h : CutRowData k μ G C)
    {x : CutFiber (HighContact k E a)} (hx : x ∈ fiberRegion (HighContact k E a) D)
    (n : ℕ) (hn : a ≤ n) :
    (∃ j, p' x n = .inl (j,n) ∧ x.site < j ∧ omegaStep (k x.site) ≤ k j) ∨
      ∃ r ≤ n, p' x n = .inr (ULift.up r) := by
  obtain ⟨hr,ht⟩ := q x hx n
  rcases hr with ⟨j,hj⟩ | hr
  · left
    obtain ⟨_,_,τ,hτ⟩ := x.valid
    obtain ⟨ν,_,hu,hl⟩ := hτ.2.2 n hn
    have hh : finStep (omegaStep (k x.site)) (n+1) ≤ addressValue k μ (p' x n) :=
      hl.trans_eq (unique_tcf _ hu ht)
    rw [hj] at hh
    have hb : omegaStep (k x.site) ≤ k j := (finStep_strictMono_base (n+1)).le_iff_le.mp hh
    exact ⟨j,hj,h.strict.lt_iff_lt.mp ((lt_omegaStep _).trans_le hb),hb⟩
  exact Or.inr hr

end InfinitaryCombinatorics.PCF
