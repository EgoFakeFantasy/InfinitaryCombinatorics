import InfinitaryCombinatorics.MAD.ImageThinning
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Positive transversals for bounded-width ideals

A uniform bound on fiber widths forces unbounded image widths. After
separating an infinite sequence of wide rows, a transversal for their
union realizes every image value in its original row.
-/

namespace InfinitaryCombinatorics.MADTheory.BlockRows
open Set SetIdeal

theorem positive_injective_width {p : ℕ → ℕ} {C : ℕ → Set ℕ} {W : Set ℕ}
    (hp : FiniteToOne p) (hc : ∀ n, (C n).Finite) (hl : ∀ x, {n | x ∈ C n}.Finite)
    (pos : Positive (blockWidth C) W)
    (uniform : ∃ r : ℕ, ∀ n v : ℕ, ((p ⁻¹' {v} ∩ W) ∩ C n : Set ℕ).encard ≤ r) :
    ∃ Z ⊆ W, Positive (blockWidth C) Z ∧ Z.InjOn p := by
  classical
  obtain ⟨r,fiber⟩ := uniform
  let M (n : ℕ) := p '' (W ∩ C n)
  have fm (n) : (M n).Finite :=
    ((hc n).subset (show W ∩ C n ⊆ C n from inter_subset_right)).image p
  have wide (k : ℕ) : ∃ n, (k : ENat) < (M n).encard := by
    by_contra! bound
    apply pos
    refine ⟨k * r,fun n => ?_⟩
    change (W ∩ C n).encard ≤ ((k * r : ℕ) : ENat)
    let B (v : ℕ) := ((p ⁻¹' {v}) ∩ W) ∩ C n
    have cover : W ∩ C n ⊆ ⋃ v ∈ (fm n).toFinset, B v := fun x m =>
      mem_iUnion₂.mpr ⟨p x,(fm n).mem_toFinset.mpr (mem_image_of_mem p m),⟨rfl,m.1⟩,m.2⟩
    calc
      _ ≤ ∑ v ∈ (fm n).toFinset, (B v).encard :=
        (encard_le_encard cover).trans ((fm n).toFinset.set_encard_biUnion_le B)
      _ ≤ ∑ _v ∈ (fm n).toFinset, (r : ENat) := Finset.sum_le_sum fun v _ => fiber n v
      _ = (M n).encard * (r : ENat) := by
        rw [Finset.sum_const,nsmul_eq_mul,(fm n).encard_eq_coe_toFinset_card]
      _ ≤ ((k * r : ℕ) : ENat) := by
        rw [Nat.cast_mul]
        exact mul_le_mul_of_nonneg_right (bound n) zero_le
  choose f big using wide
  have many : (range f).Infinite := by
    intro fin
    obtain ⟨k,hk⟩ := (fin.biUnion fun n _ => fm n).exists_encard_eq_coe
    have sub : M (f k) ⊆ ⋃ n ∈ range f, M n :=
      fun _ m => mem_iUnion₂.mpr ⟨f k,mem_range_self k,m⟩
    exact (big k).not_ge ((encard_le_encard sub).trans hk.le)
  obtain ⟨E,sub,inf,dis⟩ := thin_block_images hp hc hl many
  obtain ⟨Z,inside,inj,eq⟩ := (surjOn_image p (domain C W E)).exists_subset_injOn_image_eq
  have keep (n) (hn : n ∈ E) : M n ⊆ p '' (Z ∩ C n) := by
    rintro _ ⟨x,hx,rfl⟩
    have hit : p x ∈ p '' Z := by
      rw [eq]
      exact mem_image_of_mem p ⟨hx.1,mem_iUnion₂.mpr ⟨n,hn,hx.2⟩⟩
    obtain ⟨z,hz,same⟩ := hit
    obtain ⟨m,hm,t⟩ := mem_iUnion₂.mp (inside hz).2
    have row : m = n := by
      by_contra ne
      exact disjoint_left.mp (dis hm hn ne) ⟨z,t,same⟩ (mem_image_of_mem p hx.2)
    exact ⟨z,⟨hz,row ▸ t⟩,same⟩
  refine ⟨Z,fun _ m => (inside m).1,?_,inj⟩
  rintro ⟨k,hk⟩
  apply inf
  apply ((finite_lt_nat k).image f).subset
  intro n hn
  obtain ⟨i,rfl⟩ := sub hn
  have lt : (i : ENat) < (k : ENat) := (big i).trans_le
    ((encard_le_encard (keep _ hn)).trans ((encard_image_le p _).trans (hk _)))
  exact ⟨i,ENat.natCast_lt_natCast.mp lt,rfl⟩

end InfinitaryCombinatorics.MADTheory.BlockRows
