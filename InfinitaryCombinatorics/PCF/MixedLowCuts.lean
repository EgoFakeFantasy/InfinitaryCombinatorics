import InfinitaryCombinatorics.PCF.MixedCutSweep

/-!
# Normalized low cuts read the terminal value on every escaping joint law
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
  {X : Type u} {D : Ideal X} {p : X → Point δ} {w : X → ℕ}

/-- The cap is used to choose representatives, not to restrict the law.
No selector or disintegration of D is assumed. -/
theorem LowCutLayer.mixed_read (s : LowCutLayer k S i R e y A)
    (hr : CutRowData k μ G C) (hx : #X ≤ δ)
    (hd : D.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le (D.pushforward p))
    (hw : HeightDiverges D w) :
    HasTrueCofinality (frame (fun z => clipCut y A (w z) (p z)) D)
      (length (horizontalRow k 0 i)) := by
  have hh : HeightDiverges D (fun z => min (w z) (A (p z))) := by
    intro n
    exact D.eventually_mono (D.eventually_and (hw n)
      (show D.Eventually fun z => n < A (p z) from he _ (s.sweep.1 n)))
      fun _ hz => lt_min hz.1 hz.2
  exact (s.mixed_sweep hr hx hd he hh
    (D.eventually_of_forall fun _ => min_le_right _ _)).2

end InfinitaryCombinatorics.PCF
