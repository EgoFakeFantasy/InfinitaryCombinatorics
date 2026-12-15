import InfinitaryCombinatorics.PCF.AnchorLawSpace

/-!
# Saturate independently at each anchor, with no prescribed defect label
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
structure SaturatedSiteLaw (μ : Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (Y₀ : ℕ → Set (Point δ)) (i j : Point δ) (W : Ideal (Point δ)) : Prop where
  legal : W ∈ AnchorLawSpace μ B Y₀ i j
  maximal : ∀ Z ∈ AnchorLawSpace μ B Y₀ i j,
    RejectedBy (SiteQuery μ B) W ⊆ RejectedBy (SiteQuery μ B) Z →
      RejectedBy (SiteQuery μ B) Z ⊆ RejectedBy (SiteQuery μ B) W

theorem exists_saturated_site_law (h : (AnchorLawSpace μ B Y₀ i j).Nonempty) :
    ∃ W, SaturatedSiteLaw μ B Y₀ i j W := by
  obtain ⟨W,hw,hm⟩ := exists_maximal_rejection (SiteQuery μ B) h
    (fun _ hz => (hz 0).cut.ultra) (fun _ hz => anchor_law_space_closed hz)
  exact ⟨W,hw,hm⟩

theorem SaturatedSiteLaw.hits (h : SaturatedSiteLaw μ B Y₀ i j W)
    (hu : U ∈ AnchorLawSpace μ B Y₀ i j)
    (he : RejectedBy (SiteQuery μ B) U = RejectedBy (SiteQuery μ B) W)
    (n : ℕ) (hγ : γ < μ) :
    (U.Eventually fun t => (t,n) ∈ B γ) ↔ (W.Eventually fun t => (t,n) ∈ B γ) := by
  let p : ℕ × {ν : Cardinal.{u} // ν < μ} := (n,⟨γ,hγ⟩)
  have hs : U.Small (SiteQuery μ B p) ↔ W.Small (SiteQuery μ B p) :=
    Set.ext_iff.mp he p
  rw [(hu 0).cut.ultra.small_iff_not_eventually,
    (h.legal 0).cut.ultra.small_iff_not_eventually] at hs
  exact not_iff_not.mp hs

end InfinitaryCombinatorics.PCF
