import InfinitaryCombinatorics.PCF.CutNormalizer

/-!
# Identical scale and identical proper cuts after normalization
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

/-- Choose a full family of representatives on the initially supplied
scale; the new family changes each of the same cuts only on a small set. -/
theorem normalized_cut_reps {Y : Point δ → Cardinal.{u}} {s : Point τ → Section Y}
    {z : ℕ → Point τ} {f : ℕ → Point δ → Ordinal.{u}}
    (ht : ∀ r, ScaleCut K s (z r) (f r))
    (ha : HeightDiverges K A) :
    (∀ r, ScaleCut K s (z r) (fun l => f (min r (A l)) l)) ∧
    (∀ r, K.Eventually fun l => f r l = f (min r (A l)) l) := by
  have he (r : ℕ) : K.Eventually fun l => f r l = f (min r (A l)) l :=
    K.eventually_mono (ha r) fun l h' =>
      congrArg (fun n => f n l) (min_eq_left h'.le).symm
  exact ⟨fun r => OrdinalProduct.ExactUpper.congr (ht r) (he r),he⟩

end InfinitaryCombinatorics.PCF
