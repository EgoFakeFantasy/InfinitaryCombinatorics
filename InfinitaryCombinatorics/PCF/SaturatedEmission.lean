import InfinitaryCombinatorics.PCF.EmissionSchedule

/-!
# Build the emission after a separate reflection into the common club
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
/-- Use one panel on the actual intersection before taking any law limits.
No countable intersection of ultrafilter-large sets is used. -/
theorem TerminalPanel.saturated_emission (h : TerminalPanel k μ B (⋂ l, Y₀ l) i U V b)
    (hk : ∀ j, ℵ₀ ≤ k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) :
    ∃ Z, SaturatedEmission μ B Y₀ i U Z := by
  have aux (j) : ∃ W, (∀ l, CutLaw (Y₀ l) i W) ∧ ((AnchorLawSpace μ B Y₀ i j).Nonempty →
      SaturatedSiteLaw μ B Y₀ i j W) := by
    by_cases he : (AnchorLawSpace μ B Y₀ i j).Nonempty
    · obtain ⟨W,hw'⟩ := exists_saturated_site_law he
      exact ⟨W,fun l => (hw'.legal l).cut,fun _ => hw'⟩
    exact ⟨V j,fun l => (h.law j).enlarge (iInter_subset _ l),fun hn => (he hn).elim⟩
  choose Z hZ hz using aux
  exact ⟨Z,hZ,U.eventually_mono (h.anchor_law_spaces hk hw hB) hz⟩

theorem SaturatedEmission.reflect (h : SaturatedEmission μ B Y₀ i U V)
    (hγ : γ < μ) (he : (U.fubini V).Eventually fun t => (t,n) ∈ B γ) :
    U.Eventually fun t => (t,n) ∈ B γ :=
  U.eventually_mono (U.eventually_and h.emit ((Ideal.fubini_eventually_iff U V _).mp he))
    fun _ hj => (hj.1.legal 0).reflect n γ hγ hj.2

end InfinitaryCombinatorics.PCF
