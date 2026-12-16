import InfinitaryCombinatorics.PCF.MenuMaximum

/-!
# Full support spectrum of every subfamily, not just its tail spectrum
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {A : Type u} {χ τ ν : Cardinal.{u}} {u₀ : A → Cardinal.{u}}
  {B : Cardinal.{u} → Set A} {d : ℕ → A} {r : ℕ → ℕ} {M : ℕ → Set A}
  {S : Set ℕ} {P Q : Set A} {N n m : ℕ} {U : Ideal A}

theorem FloorMenu.spectrum (v : FloorMenu χ u₀ B r M)
    (w : FloorMatrix χ u₀ B d) (S : Set ℕ) (hχ : χ < τ) :
    OnSupport u₀ (menuSupport M S) τ ↔
      (∃ m ∈ S, τ = finStep χ (r m+1)) ∨
      (τ = Order.succ (omegaStep χ) ∧ ∀ n, ∃ m ∈ S, n < r m) := by
  constructor
  · intro ht
    obtain ⟨N,hN⟩ := w.cover
    rcases (w.cover_bound (v.sub hN) ht).eq_or_lt with he|he
    · exact Or.inr ⟨he,(v.max_iff w).mp (he ▸ ht)⟩
    obtain ⟨n,rfl⟩ := w.first_case ht hχ he
    obtain ⟨m,hm,hn⟩ := v.identify w ht
    exact Or.inl ⟨m,hm,by rw [hn]⟩
  rintro (⟨m,hm,rfl⟩|⟨rfl,hs⟩)
  · exact (v.hit m).mono fun _ hx => mem_iUnion₂.mpr ⟨m,hm,hx⟩
  exact (v.max_iff w).mpr hs

end InfinitaryCombinatorics.PCF
