import InfinitaryCombinatorics.PCF.RecoveredRowValue

/-!
# One set of good sites for all deeper competing laws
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
  {A X : Set (Point δ)} {W : Ideal (Point δ)} {a : ULift.{u} ℕ → Cardinal.{u}}
  {x : ℕ → Point δ} {z : ℕ → Set ℕ} {q : ℕ → Cardinal.{u}}
  {Y₀ : ℕ → Set (Point δ)} {a₀ : ℕ → Cardinal.{u}} {d₀ : ℕ}
  {H : ℕ → Point δ → Ideal (Point δ)} {c : ℕ → Point δ → Cardinal.{u}}
  {s₀ : ℕ → Point δ} {κ : Cardinal.{u}} {R₀ : Set (Point δ)}
def DeepAnchorBound (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (Y₀ : ℕ → Set (Point δ))
    (i j : Point δ) (a n : ℕ) (ν : Cardinal.{u}) : Prop :=
  ∀ l ≥ a, ∀ W, CutLaw (Y₀ l) i W → RowAnchor μ B j W →
    (W.Eventually fun t => (t,n+1) ∈ B ν) ∧
    ∀ γ, HasTrueCofinality (frame (pairedRow k (fun _ => n)) W) (length γ) → γ ≤ ν

theorem BoundsAtSite.deep {l : ℕ} (h : BoundsAtSite k μ B (Y₀ l) i j n ν)
    (ha : Antitone Y₀) : DeepAnchorBound k μ B Y₀ i j l n ν := by
  intro m hm W hW hx
  exact h.2 W (hW.enlarge (ha hm)) hx

theorem DeepAnchorBound.weaken {l m : ℕ}
    (h : DeepAnchorBound k μ B Y₀ i j l n ν) (hle : l ≤ m) :
    DeepAnchorBound k μ B Y₀ i j m n ν :=
  fun _ ht => h _ (hle.trans ht)

/-- A whole U-large set works simultaneously for the displayed depths
in the first conjunct. Existence of actual panels is a separate field
of StablePanelLaw. -/
def FinitePanelScreen (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (Y₀ : ℕ → Set (Point δ))
    (i : Point δ) (U : Ideal (Point δ)) (τ : Cardinal.{u})
    (q : ℕ → Cardinal.{u}) (a N m : ℕ) : Prop :=
  (U.Eventually fun j => ∀ n ≥ a, n < N → DeepAnchorBound k μ B Y₀ i j m n (q n)) ∧
  ∀ n ≥ a, n < N → ∀ l ≥ m, ∀ V b, ExactPanel k μ B (Y₀ l) i U τ V b →
    ReadsRowValue k n (q n) U V

end InfinitaryCombinatorics.PCF
