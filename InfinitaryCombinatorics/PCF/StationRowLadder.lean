import InfinitaryCombinatorics.PCF.CommonRawLaws
import InfinitaryCombinatorics.PCF.FrechetMinima

/-!
# One cofinal ladder with simultaneous true values on the Fréchet ideal
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

universe u₀
variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {J : Type u₀}

/-- All functions and laws remain on the original index domain. M can
include countably many separate requirements on the chosen ladder. -/
structure StationRowLadder (k : Point δ → Cardinal.{u}) (X : Set (Point δ)) (i : Point δ)
    (M : ℕ → Point δ → Prop) (v : ℕ → Point δ → ℕ)
    (e : ℕ → Point δ) (c : ℕ → Cardinal.{u}) : Prop where
  increasing : StrictMono e
  sites : ∀ m, e m ∈ X ∩ Iio i
  finalSeg : ∀ t < i, ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j => t < j
  tests : ∀ n, ((Ideal.finiteSet ℕ).pushforward e).Eventually (M n)
  actual : ∀ n, HasTrueCofinality (frame (fun l => horizontalRow k (v n l) l)
    ((Ideal.finiteSet ℕ).pushforward e)) (length (c n))
  stable : ∀ U : Ideal (Point δ), U.IsUltrafilterDual → ((Ideal.finiteSet ℕ).pushforward e).Le U →
    ∀ n, HasTrueCofinality (frame (fun l => horizontalRow k (v n l) l) U) (length (c n))

theorem StationRowLadder.read (p : StationRowLadder k X i M v e c)
    (hv : ∀ l, v n l = m) :
    ∃ U : Ideal (Point δ), CutLaw X i U ∧
      HasTrueCofinality (frame (horizontalRow k m) U) (length (c n)) := by
  obtain ⟨U,hU,he⟩ := exists_ultrafilterDual_ideal_extending _
    (Ideal.finiteSet_isProper (I := ℕ) |>.pushforward e)
  have h : CutLaw X i U :=
    ⟨hU,he _ ((Ideal.finiteSet ℕ).eventually_of_forall p.sites),
      fun l hl => he _ (p.finalSeg _ hl)⟩
  have ha : (fun l => horizontalRow k (v n l) l) = horizontalRow k m := by
    funext l
    rw [hv]
  exact ⟨U,h,ha ▸ p.stable U hU he n⟩

end InfinitaryCombinatorics.PCF
