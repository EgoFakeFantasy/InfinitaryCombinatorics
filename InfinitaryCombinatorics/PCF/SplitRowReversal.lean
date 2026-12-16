import InfinitaryCombinatorics.PCF.SplitEarlierRead

/-!
# Genuine reverse ordering on the same marginal law for every outer late row
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}
  {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}
  {V' : Ideal (Point δ × ℕ)}
  {Z : Point δ → ℕ → Point δ → Ordinal.{u}}
  {D : Point δ → Cardinal.{u}} {B : Point δ → ℕ → Cardinal.{u}}
  {R' : ℕ} {T : Set (Point δ)}
  {s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (a+n+1))}
  {Y : Point τ → Section D}
  {F : Point τ → Section (fun l => finStep (k l) (a+n+1))}
  {α : Point τ} {z : Section D} {g' : Point δ → Ordinal.{u}} {r l : ℕ}

/-- The normalizations off the large set have no effect on the
strict comparison. Coordinates are ordered one way; true cofinalities
are strictly ordered the other way. -/
structure OuterRowReversal (k : Point δ → Cardinal.{u}) (K : Ideal (Point δ))
    (d : ℕ) (c : ℕ → Cardinal.{u}) (A : Point δ → Cardinal.{u})
    (ν : Cardinal.{u}) : Prop where
  large : K.Eventually fun j => horizontalRow k 0 j < A j
  top : HasTrueCofinality (frame A K) (length ν)
  reverse : ∀ l, (K.Eventually fun j => horizontalRow k (aboveSlot d l j) j < A j) ∧
    HasTrueCofinality (frame (fun j => horizontalRow k (aboveSlot d l j) j) K)
      (length (c l)) ∧ ν < c l

theorem FirstGapLadder.reverse_all (p : FirstGapLadder k μ T i t d e c)
    (ha : ∀ j, ℵ₀ ≤ k j) (hk : K.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    {A : Point δ → Cardinal.{u}} (hA : K.Eventually fun j => horizontalRow k 0 j < A j)
    (hν : ν < omegaStep (k i))
    (ht : HasTrueCofinality (frame A K) (length ν)) :
    OuterRowReversal k K d c A ν := by
  refine ⟨hA,ht,fun l => ⟨?_,p.toStationRowLadder.slot_extension ha hk he l,?_⟩⟩
  · cases l with
    | zero => exact hA
    | succ l =>
      exact K.eventually_mono hA fun j hj =>
        ((finStep_lt_omegaStep (k j) (d+l+1)).trans (Order.lt_succ _)).trans hj
  cases l with
  | zero => exact hν.trans ((lt_omegaStep _).trans p.higher)
  | succ l => exact hν.trans ((lt_finStep_succ _ _).trans_le (p.late l).1)

theorem SimultaneousFirstBlock.above_terminal
    (p : SimultaneousFirstBlock k μ S i t a R e c b) (hm : 0 < m) :
    horizontalRow k 0 i < c (m+1) := by
  have h1 : horizontalRow k 0 i = finStep (omegaStep (k i)) (0+1) := rfl
  rw [h1]
  exact ((finStep_strictMono _) (show 0+1 < a+m+1 by omega)).trans_le (p.late m).1

end InfinitaryCombinatorics.PCF
