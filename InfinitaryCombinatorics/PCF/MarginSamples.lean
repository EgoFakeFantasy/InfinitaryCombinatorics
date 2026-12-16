import InfinitaryCombinatorics.PCF.MarginComparison

/-!
# Source sites, indexed readings and the common returned margin
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ τ ν : Cardinal.{u}} {i : Point δ} {T : Set (Point δ)}
  {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {A B : Point δ → ℕ → Cardinal.{u}}
  {K : Ideal (Point δ)} {P : ℕ → Point δ → Point δ → Prop}

/-- Independent of the arithmetic of the input rows. The lengths
need not be coordinates of the input, or lie below its supremum. -/
structure MarginInput (T : Set (Point δ)) (A B : Point δ → ℕ → Cardinal.{u})
    (x : Point δ → ℕ → Point δ) : Prop where
  factors : ∀ j n, (A j n).IsRegular ∧ δ < A j n
  labels : ∀ j n, (B j n).IsRegular ∧ δ < B j n
  below : ∀ i ∈ T, ∀ m, x i m < i
  reaches : ∀ i ∈ T, ∀ l < i, (innerCutLaw x i).Eventually fun j => l < j
  reads : ∀ i ∈ T, ∀ K : Ideal (Point δ), K.IsUltrafilterDual → (innerCutLaw x i).Le K →
    ∀ n, HasTrueCofinality (frame (fun j => A j n) K) (length (B i n))

/-- Owners are chosen just once. All orders, including all countably
many coordinates, are then tested at that same sequence of owners. -/
structure ReturnedMargins (T : Set (Point δ)) (B : Point δ → ℕ → Cardinal.{u})
    (i : Point δ) (e : ℕ → Point δ) : Prop where
  increasing : StrictMono e
  sites : ∀ m, e m ∈ T ∩ Iio i
  tails : ∀ l < i, ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j => l < j
  lower : ∀ K : Ideal (Point δ), K.IsUltrafilterDual →
    ((Ideal.finiteSet ℕ).pushforward e).Le K → ∀ n τ,
    HasTrueCofinality (frame (fun j => B j n) K) (length τ) → B i n ≤ τ

end InfinitaryCombinatorics.PCF
