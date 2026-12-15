import InfinitaryCombinatorics.PCF.FiniteLowScreen

/-!
# Decode the first successful test at the receiving site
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
/-- Use the floor as total fallback only when no height works. -/
noncomputable def screenHeight (B : Cardinal.{u} → Set (Point δ × ℕ))
    (F₀ : Finset Cardinal.{u}) (d : ℕ) (j : Point δ) : ℕ := by
  classical
  exact if h : ∃ n, clearsScreen B F₀ d n j then Nat.find h else d

theorem floor_le_screenHeight (j : Point δ) : d ≤ screenHeight B F₀ d j := by
  classical
  unfold screenHeight
  split
  · rename_i h
    exact (Nat.find_spec h).1
  exact le_rfl

theorem first_screen_height (h : clearsScreen B F₀ d n j)
    (hl : ∀ m < n, ¬ clearsScreen B F₀ d m j) :
    screenHeight B F₀ d j = n := by
  classical
  have he : ∃ m, clearsScreen B F₀ d m j := ⟨_,h⟩
  rw [screenHeight,dif_pos he]
  exact le_antisymm (Nat.find_min' he h)
    (le_of_not_gt (fun hm => hl _ hm (Nat.find_spec he)))

theorem law_first_screen_height (hu : U.IsUltrafilterDual)
    (h : U.Eventually (clearsScreen B F₀ d n))
    (hl : ∀ m < n, ¬ U.Eventually (clearsScreen B F₀ d m)) :
    U.Eventually fun t => screenHeight B F₀ d t = n := by
  have hs := finite_site_tests (U := U) (F := Finset.range n)
    (P₁ := fun m t => ¬ clearsScreen B F₀ d m t)
    (fun m hm => (hu.eventually_or_eventually_not _).resolve_left
      (hl m (Finset.mem_range.mp hm)))
  exact U.eventually_mono (U.eventually_and h hs) fun _ ht =>
    first_screen_height ht.1 fun _ hm => ht.2 _ (Finset.mem_range.mpr hm)

end InfinitaryCombinatorics.PCF
