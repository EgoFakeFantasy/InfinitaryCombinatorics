import InfinitaryCombinatorics.PCF.EmissionExitCode

/-!
# Decode every low finite screen after the source-law choice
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
  {N₀ : Point δ → ℕ} {F₀ : Finset Cardinal.{u}} {e : ℕ → ℕ}
def DecodedHeight (μ : Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (Y₀ : ℕ → Set (Point δ)) (i : Point δ) (U : Ideal (Point δ))
    (V : Point δ → Ideal (Point δ)) (g : Point δ → ℕ) : Prop :=
  U.Eventually fun j => ∃ n ≤ g j, (V j).Eventually (fun t => g t = n) ∧
    ∀ H : ℕ → Point δ → Ideal (Point δ), (∀ p, UniversalAnchorKernel μ B Y₀ i (H p)) →
      ∀ p, (anchorWalk H (V j) p).Eventually (fun t => g t = n)

theorem SiteScheduleWitness.decode (h : SiteScheduleWitness k μ B Y₀ i τ U V)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hf : ∀ γ ∈ F₀, γ < τ) (d : ℕ) :
    DecodedHeight μ B Y₀ i U V (screenHeight B F₀ d) ∧
      (U.fubini V).Eventually (fun t => clearsScreen B F₀ d (screenHeight B F₀ d t) t) := by
  have hs (γ) (hγ : γ ∈ F₀) : U.Eventually fun j => (j,0) ∉ B γ :=
    (h.source.ultra.eventually_or_eventually_not _).resolve_left fun he =>
      (hf γ hγ).not_ge (terminal_le_of_mem hk hp hB h.source.ultra h.defect.value he)
  have he := U.eventually_and h.emission.emit (finite_site_tests hs)
  have ha := U.eventually_mono he fun _ hj => hj.1.decode
    (fun γ hγ => (hf γ hγ).trans h.defect.below)
    (let ⟨a,ha⟩ := missing_screen_tail hk hw hB hj.2 d; ⟨a,ha a le_rfl⟩)
  constructor
  · apply U.eventually_mono ha
    rintro j ⟨n,hn,hv,hh⟩
    exact ⟨n,hn,(V j).eventually_mono hv (fun _ ht => ht.1),fun H hH p =>
      (anchorWalk H (V j) p).eventually_mono (hh H hH p) (fun _ ht => ht.1)⟩
  apply (Ideal.fubini_eventually_iff U V _).mpr
  apply U.eventually_mono ha
  rintro j ⟨n,_,hv,_⟩
  exact (V j).eventually_mono hv fun t ht => by rw [ht.1]; exact ht.2

end InfinitaryCombinatorics.PCF
