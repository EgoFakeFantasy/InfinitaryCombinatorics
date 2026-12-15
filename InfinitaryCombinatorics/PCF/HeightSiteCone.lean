import InfinitaryCombinatorics.PCF.HeightCountableGap
import InfinitaryCombinatorics.PCF.GraphReadout
import InfinitaryCombinatorics.PCF.SinglePacketGraph

/-!
# Convert simultaneous pointwise tails to cones at a fixed site law

All thresholds can depend on the site. A single height above the
threshold in the reduced order suffices to read out the given tail.
For finite packets the terminal law is never thinned or replaced.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {τ : Cardinal.{u}}
  {C : Set I} {B : Cardinal.{u} → Set (I × ℕ)}
  {F : ℕ → Set I} {p : I → ℕ → I} {U : Ideal I}

theorem heightCone_of_eventual_tail {D : I → ℕ → Prop}
    (he : U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, D i n) :
    ∃ d : I → ℕ, ∀ g : I → ℕ, (U.Eventually fun i => d i < g i) →
      U.Eventually fun i => D i (g i) := by
  classical
  have hex (i) : ∃ m, (∃ m : ℕ, ∀ n ≥ m, D i n) → ∀ n ≥ m, D i n := by
    by_cases hi : ∃ m : ℕ, ∀ n ≥ m, D i n
    · obtain ⟨m,hm⟩ := hi
      exact ⟨m,fun _ => hm⟩
    exact ⟨0,fun h => (hi h).elim⟩
  choose d hd using hex
  exact ⟨d,fun g hg => U.eventually_mono (U.eventually_and he hg) fun i hi =>
    hd i hi.1 _ hi.2.le⟩

/-- Fixed-law success reads both the source and its actual
same-height replacement on exactly the given site ultrafilter. -/
def JointHeightValue (k : I → Cardinal.{u}) (F : ℕ → Set I) (p : I → ℕ → I)
    (U : Ideal I) (τ : Cardinal.{u}) (g : I → ℕ) : Prop :=
  (U.Eventually fun i => p i (g i) ∈ F (g i)) ∧
    HasTrueCofinality (frame (fun i => finStep (k i) (g i+1)) U) (length τ) ∧
    HasTrueCofinality (frame (fun i => finStep (k (p i (g i))) (g i+1)) U) (length τ)

/-- Below τ, every generator is eventually avoided by *all*
sufficiently high raw graphs modulo U. -/
theorem raw_height_lower_cone (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    (P : (I → ℕ) → Prop) (ν : Cardinal.{u}) (hlt : ν < τ) :
    HeightCone U P (fun g => (heightLaw U (fun i n => (i,n+1)) g).Small (B ν)) := by
  have hs : U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, (i,n+1) ∈ B (rowArray k (i,n+1)) :=
    U.eventually_of_forall fun _ => ⟨0,fun _ _ =>
      (hB.generates _).fiber (rowArray_regular hk) (rowArray_progressive hk hp) rfl⟩
  obtain ⟨d,hd⟩ := heightCone_of_eventual_tail (D := fun i n => (i,n+1) ∉ B ν)
    (rowTail_avoids (r := fun i n => (i,n+1)) hk hp hw hB hu ht hs hlt)
  exact ⟨d,fun g _ h => U.subset_small (hd g h) fun _ hi hh => hh hi⟩

end InfinitaryCombinatorics.PCF
