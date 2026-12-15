import InfinitaryCombinatorics.PCF.RefinedPrefixTrace

/-!
# Preselecting only the labels forced by the first dominant trace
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
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {Q S A₁ D₁ E₁ : Set (Point δ)}
  {A₀ : Set (Point δ × ℕ)}
theorem terminal_tcf_support
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (he : U.Eventually fun j => (j,0) ∈ A₀) :
    OnSupport (rowArray k) A₀ τ := by
  let z (j : Point δ) := (j,0)
  have hp' (x) : #(Point δ) < rowArray k x := by
    rcases x with ⟨j,_|n⟩
    · exact (hp j).trans ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (hp j).trans (lt_finStep_succ _ n)
  exact ⟨U.pushforward z,hu.pushforward z,
    fun hn => ((hu.pushforward z).small_iff_not_eventually _).mp hn he,
    (readout_tcf_iff z (rowArray_regular hk) hp' hu τ).mpr ht⟩

theorem terminal_tcf_possible
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)) :
    Possible (rowArray k) τ := by
  obtain ⟨W,hw,_,ht'⟩ := terminal_tcf_support (A₀ := univ)
    hk hp hu ht (U.eventually_of_forall fun _ => trivial)
  obtain ⟨ν,hν,hv⟩ := ultra_tcf_indexed (rowArray_regular hk) hw
  exact ⟨unique_tcf _ hv ht' ▸ hν,W,hw,ht'⟩

/-- One name per cut suffices: the maximum at a given defective
cut is unique even though its tail laws need not be. -/
theorem DominantTrace.label_list (h : DominantTrace k μ B E R)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) :
    ∃ b : Point δ → Cardinal.{u}, (∀ j, Possible (rowArray k) (b j)) ∧
      ∀ j W ν, CutLaw R j W → TerminalDefect k μ W ν → b j = ν := by
  have he (j) : ∃ γ, Possible (rowArray k) γ ∧
      ∀ W ν, CutLaw R j W → TerminalDefect k μ W ν → γ = ν := by
    by_cases hz : ∃ W ν, CutLaw R j W ∧ TerminalDefect k μ W ν
    · obtain ⟨W,ν,hw,hd⟩ := hz
      exact ⟨ν,terminal_tcf_possible hk hp hw.ultra hd.value,fun Z ρ hZ he =>
        (h j W ν hw hd).2.1.unique (h j Z ρ hZ he).2.1⟩
    exact ⟨_,terminal_tcf_possible (k := k) hk hp (Ideal.excludePoint_isUltrafilterDual j)
      (principal_tcf (a := horizontalRow k 0) (fun t => rowArray_regular hk (t,0)) j),
      fun W ν hw hd => (hz ⟨W,ν,hw,hd⟩).elim⟩
  choose b hb hb' using he
  exact ⟨b,hb,hb'⟩

end InfinitaryCombinatorics.PCF
