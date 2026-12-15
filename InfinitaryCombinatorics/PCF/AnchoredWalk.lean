import InfinitaryCombinatorics.PCF.AnchorTransition

/-!
# Different kernels may be chosen at successive steps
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
def anchorWalk (H : ℕ → Point δ → Ideal (Point δ)) (W : Ideal (Point δ)) :
    ℕ → Ideal (Point δ) := Nat.rec W (fun m Z => Z.fubini (H m))

theorem anchorWalk.cut (h : ∀ l, CutLaw (Y₀ l) i W)
    (hh : ∀ m, UniversalAnchorKernel μ B Y₀ i (H m)) (m l : ℕ) :
    CutLaw (Y₀ l) i (anchorWalk H W m) := by
  induction m generalizing l with
  | zero => exact h l
  | succ m ih => exact (hh m).join l (ih (l+1))

theorem SaturatedSiteLaw.walk (h : SaturatedSiteLaw μ B Y₀ i j W)
    (hh : ∀ m, UniversalAnchorKernel μ B Y₀ i (H m)) (m : ℕ) :
    SaturatedSiteLaw μ B Y₀ i j (anchorWalk H W m) ∧
      RejectedBy (SiteQuery μ B) (anchorWalk H W m) = RejectedBy (SiteQuery μ B) W := by
  induction m with
  | zero => exact ⟨h,rfl⟩
  | succ m ih =>
    obtain ⟨hs,he⟩ := ih.1.step (hh m)
    exact ⟨hs,he.trans ih.2⟩

theorem SaturatedSiteLaw.walk_hits (h : SaturatedSiteLaw μ B Y₀ i j W)
    (hh : ∀ m, UniversalAnchorKernel μ B Y₀ i (H m)) (m n : ℕ) (hγ : γ < μ) :
    ((anchorWalk H W m).Eventually fun t => (t,n) ∈ B γ) ↔
       (W.Eventually fun t => (t,n) ∈ B γ) :=
  h.hits (h.walk hh m).1.legal (h.walk hh m).2 n hγ

end InfinitaryCombinatorics.PCF
