import InfinitaryCombinatorics.PCF.MenuSpectrum

/-!
# Entire orthogonal spectrum misses the first regular block
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {A : Type u} {χ τ ν : Cardinal.{u}} {u₀ : A → Cardinal.{u}}
  {B : Cardinal.{u} → Set A} {d : ℕ → A} {r : ℕ → ℕ} {M : ℕ → Set A}
  {S : Set ℕ} {P Q : Set A} {N n m : ℕ} {U : Ideal A}

theorem FloorMatrix.gap (w : FloorMatrix χ u₀ B d)
    (hN : CoversFloor χ B N) (hq : ∀ y ∈ Q, y ∉ MenuHats χ B N)
    (hχ : χ < τ) (hτ : τ ≤ Order.succ (omegaStep χ)) :
    ¬OnSupport u₀ Q τ := by
  intro ht
  have hs : B τ ⊆ MenuHats χ B N := by
    rcases hτ.eq_or_lt with rfl|he
    · exact fun _ h => Or.inl h
    obtain ⟨n,rfl⟩ := w.first_case ht hχ he
    exact hN n
  obtain ⟨U,hu,hq',ht⟩ := ht
  have hp : U.Eventually Q := Classical.byContradiction fun h =>
    hq' ((hu.small_iff_not_eventually _).mpr h)
  have he := (w.system.readout_iff w.regular w.prog w.prog hu.1 id).mp ht
  exact hu.1.not_eventually_of_forall_not (fun _ h => hq _ h.1 (hs h.2))
    (U.eventually_and hp he.1)

end InfinitaryCombinatorics.PCF
