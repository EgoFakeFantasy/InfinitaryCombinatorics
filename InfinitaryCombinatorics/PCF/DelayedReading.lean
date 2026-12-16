import InfinitaryCombinatorics.PCF.FixedAddressPullback

/-!
# A genuine later-address reversal in one positive row
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {W : Point δ → Ideal (Point δ)} {s : ℕ → Point δ → Point δ} {l : ℕ}
structure DelayedReading (k : Point δ → Cardinal.{u})
    (W : Point δ → Ideal (Point δ)) (s : ℕ → Point δ → Point δ)
    (i : Point δ) (U : Ideal (Point δ)) (n r : ℕ) (ν : Cardinal.{u}) : Prop where
  level : n ≤ r
  direct : HasTrueCofinality (frame (horizontalRow k (n+1)) U) (length ν)
  large : finStep (omegaStep (k i)) (n+1) ≤ ν
  summed : HasTrueCofinality (frame (horizontalRow k (n+1)) (U.fubini W))
    (length (finStep (k i) (r+1)))
  delayed : HasTrueCofinality (frame (horizontalRow k (n+1) ∘ s n) U)
    (length (finStep (k i) (r+1)))
  addresses : U.Eventually fun j => j < s n j ∧ s n j < i ∧ omegaStep (k j) ≤ k (s n j) ∧
    HasTrueCofinality (frame (horizontalRow k (n+1)) (W j)) (length (finStep (k (s n j)) (n+1)))

theorem DelayedReading.smaller {r : ℕ} (h : DelayedReading k W s i U n r ν) :
    finStep (k i) (r+1) < ν :=
  (finStep_lt_omegaStep _ _).trans ((lt_finStep_succ _ n).trans_le h.large)

theorem DelayedReading.larger_factors {r : ℕ} (h : DelayedReading k W s i U n r ν) :
    U.Eventually fun j => finStep (k j) (n+1) < k (s n j) :=
  U.eventually_mono h.addresses fun _ hj => (finStep_lt_omegaStep _ _).trans_le hj.2.2.1

end InfinitaryCombinatorics.PCF
