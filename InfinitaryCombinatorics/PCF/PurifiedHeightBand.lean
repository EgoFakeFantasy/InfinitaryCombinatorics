import InfinitaryCombinatorics.PCF.AddressHeightThin

/-!
# The true product over the entire surviving band, modulo bounded heights
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν γ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j : Point δ} {C E T R D : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {n d N : ℕ}
  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {F : Set Cardinal.{u}} {Z Y : Set ℕ} {L : Ideal (ULift.{u} ℕ)}
  {K : Ideal (Point δ × ℕ)}
/-- Ignore everything off the chosen band and every bounded set of heights.
Do not choose a single address per height. -/
def bandIdeal (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R : Set (Point δ)) (i : Point δ) (τ : Cardinal.{u})
    (F : Set Cardinal.{u}) (Z : Set ℕ) : Ideal (Point δ × ℕ) where
  Small A := ∃ a, ∀ n ≥ a, n ∈ Z → ∀ x ∈ cleanLayer k B R i τ F n, ¬ A (x,n+1)
  empty_small := ⟨0,fun _ _ _ _ _ h => h⟩
  subset_small := by
    rintro _ _ ⟨a,ha⟩ hs
    exact ⟨a,fun n hn hz x hx h => ha n hn hz x hx (hs _ h)⟩
  union_small := by
    rintro _ _ ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨max a b,?_⟩
    rintro n hn hz x hx (h|h)
    · exact ha n (le_of_max_le_left hn) hz x hx h
    exact hb n (le_of_max_le_right hn) hz x hx h

theorem PurifiedBand.trace (h : PurifiedBand k B R i τ F Z)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) (hB : JechSystem (rowArray k) B)
    (he : (bandIdeal k B R i τ F Z).IsProper) :
    SpectralTrace (rowArray k) (bandIdeal k B R i τ F Z) τ τ := by
  apply spectralTrace_of_tests (rowArray_regular hk) (rowArray_progressive hk hp)
    hB.generates he (E := univ)
  · exact Ideal.eventually_of_forall _ (fun _ => trivial)
  · exact ⟨0,fun _ _ _ _ hx hn => hn hx.1⟩
  exact fun ν hν _ => h.disjoint ν hν

end InfinitaryCombinatorics.PCF
