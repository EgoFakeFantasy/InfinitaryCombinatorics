import InfinitaryCombinatorics.PCF.ScheduleDecoding

/-!
# Transport generator hits on a receiving site's own height graph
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
theorem hit_at_constant_height {g : Point δ → ℕ}
    (he : W.Eventually fun t => g t = n) :
    (W.Eventually fun t => (t,e (g t)+1) ∈ B γ) ↔
      (W.Eventually fun t => (t,e n+1) ∈ B γ) := by
  constructor
  · intro h
    exact W.eventually_mono (W.eventually_and he h) fun t ht => ht.1 ▸ ht.2
  intro h
  exact W.eventually_mono (W.eventually_and he h) fun t ht => by rw [ht.1]; exact ht.2

theorem DecodedHeight.graph_hits {g : Point δ → ℕ} (h : DecodedHeight μ B Y₀ i U V g)
    (hs : SaturatedEmission μ B Y₀ i U V)
    (hh : ∀ j m, UniversalAnchorKernel μ B Y₀ i (J j m)) (M : Point δ → ℕ)
    (e : ℕ → ℕ) (hγ : γ < μ) :
    ((U.fubini (scheduledReturn V J M)).Eventually fun t => (t,e (g t)+1) ∈ B γ) ↔
      ((U.fubini V).Eventually fun t => (t,e (g t)+1) ∈ B γ) := by
  have he : U.Eventually fun j =>
      ((scheduledReturn V J M j).Eventually fun t => (t,e (g t)+1) ∈ B γ) ↔
        ((V j).Eventually fun t => (t,e (g t)+1) ∈ B γ) := by
    apply U.eventually_mono (U.eventually_and h (hs.same_site_hits hh M))
    rintro j ⟨⟨n,_,hv,hw⟩,hj⟩
    exact (hit_at_constant_height (hw _ (hh j) (M j))).trans
      ((hj _ _ hγ).trans (hit_at_constant_height hv).symm)
  rw [Ideal.fubini_eventually_iff,Ideal.fubini_eventually_iff]
  exact ⟨fun ht => U.eventually_mono (U.eventually_and he ht) (fun _ h' => h'.1.mp h'.2),
    fun ht => U.eventually_mono (U.eventually_and he ht) (fun _ h' => h'.1.mpr h'.2)⟩

end InfinitaryCombinatorics.PCF
