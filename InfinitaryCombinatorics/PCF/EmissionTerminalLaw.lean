import InfinitaryCombinatorics.PCF.SaturatedEmission

/-!
# All allowed emissions preserve the true original terminal defect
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
theorem SaturatedEmission.defect (h : SaturatedEmission μ B Y₀ i U V)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) (hB : JechSystem (rowArray k) B)
    (hr : Y₀ 0 ⊆ E) (htop : PrefixTop k E i τ)
    (hu : U.IsUltrafilterDual) (ht : TerminalDefect k μ U τ) :
    TerminalDefect k μ (U.fubini V) τ := by
  have hl := h.join hu 0
  obtain ⟨ρ,_,hρ⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun j => rowArray_regular hk (j,0)) hl.ultra
  have hle := htop.2 _ ((hl.enlarge hr).on_prefix hρ)
  have hge := terminal_le_of_mem hk hp hB hu ht.value
    (h.reflect (hle.trans_lt ht.below) (terminal_generator_large hk hp hB hl.ultra hρ))
  exact ⟨ht.below,ht.missing,le_antisymm hle hge ▸ hρ⟩

theorem SaturatedEmission.same_site_hits (h : SaturatedEmission μ B Y₀ i U V)
    (hh : ∀ j m, UniversalAnchorKernel μ B Y₀ i (J j m)) (M : Point δ → ℕ) :
    U.Eventually fun j => ∀ n : ℕ, ∀ γ < μ,
      ((scheduledReturn V J M j).Eventually fun t => (t,n) ∈ B γ) ↔
        ((V j).Eventually fun t => (t,n) ∈ B γ) :=
  U.eventually_mono h.emit fun j hj n _ hγ => hj.walk_hits (hh j) (M j) n hγ

end InfinitaryCombinatorics.PCF
