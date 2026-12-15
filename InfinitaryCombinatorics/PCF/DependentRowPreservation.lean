import InfinitaryCombinatorics.PCF.EmissionTerminalLaw

/-!
# Recover the true inner value at a row indexed by the emitting site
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
  {J : Point δ → ℕ → Point δ → Ideal (Point δ)}
  {M : Point δ → ℕ} {Z₀ : Point δ → Ideal (Point δ)}
/-- On one set of emitting sites (chosen before the schedule or row),
the low value of any requested row survives. -/
theorem SaturatedEmission.site_readings (h : SaturatedEmission μ B Y₀ i U V)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) (hB : JechSystem (rowArray k) B) :
    U.Eventually fun j =>
      ∀ H : ℕ → Point δ → Ideal (Point δ), (∀ m, UniversalAnchorKernel μ B Y₀ i (H m)) →
        ∀ m n ν, ν < μ →
          HasTrueCofinality (frame (pairedRow k (fun _ => n)) (V j)) (length ν) →
          HasTrueCofinality (frame (pairedRow k (fun _ => n)) (anchorWalk H (V j) m))
            (length ν) := by
  apply U.eventually_mono h.emit
  intro j hj H hh m n ν hl ht
  have hu := (hj.legal 0).cut.ultra
  have hw := ((hj.walk hh m).1.legal 0).cut.ultra
  obtain ⟨γ,_,hv⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => n))
    (fun t => rowArray_regular hk (t,n+1)) hw
  have hle := pairedRow_le_of_generator hk hp hB hw hv
    ((hj.walk_hits hh m (n+1) hl).mpr (pairedRow_generator hk hp hB hu ht))
  have hge := pairedRow_le_of_generator hk hp hB hu ht
    ((hj.walk_hits hh m (n+1) (hle.trans_lt hl)).mp (pairedRow_generator hk hp hB hw hv))
  exact le_antisymm hle hge ▸ hv

theorem SaturatedEmission.return_law (h : SaturatedEmission μ B Y₀ i U V)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) (hB : JechSystem (rowArray k) B)
    (hr : Y₀ 0 ⊆ E) (htop : PrefixTop k E i τ)
    (hu : U.IsUltrafilterDual) (ht : TerminalDefect k μ U τ)
    (hh : ∀ j m, UniversalAnchorKernel μ B Y₀ i (J j m)) (M : Point δ → ℕ) :
    TerminalDefect k μ (U.fubini (scheduledReturn V J M)) τ :=
  (h.schedule hh M).defect hk hp hB hr htop hu ht

end InfinitaryCombinatorics.PCF
