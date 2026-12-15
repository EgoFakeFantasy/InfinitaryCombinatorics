import InfinitaryCombinatorics.PCF.TrueRowCover

/-!
# An actual finite-row value reflects a low covering generator

The range inclusion is applied at the original input height. It
can supply a different site s, possibly beyond the cut; it need
not identify s with the cut itself.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

theorem row_cover_reflect (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B)
    (hr : ∀ τ < μ, OnSupport (fun t => finStep (k t) (n+1)) C τ →
      τ ∈ range (fun t => finStep (k t) (n+1)))
    (hu : CutLaw C i U) (ht : HasTrueCofinality (frame (pairedRow k (fun _ => n)) U)
      (length ν)) (hj : (j,n+1) ∈ B ν)
    (hγ : γ < μ) (he : U.Eventually fun t => (t,n+1) ∈ B γ) :
    (j,n+1) ∈ B γ := by
  have hν := (pairedRow_le_of_generator hk hp hB hu.ultra ht he).trans_lt hγ
  obtain ⟨s,hs⟩ := hr _ hν ⟨U,hu.ultra,fun hn =>
    (hu.ultra.small_iff_not_eventually _).mp hn
      (U.eventually_mono hu.sites fun _ h => h.1),ht⟩
  have hs' : rowArray k (s,n+1) = ν := hs
  have hm : (s,n+1) ∈ B γ := by
    apply ((hB.closed _).subset : pcfClosure (rowArray k) (B γ) ⊆ _)
    change OnSupport (rowArray k) (B γ) (rowArray k (s,n+1))
    rw [hs']
    have hw := hu.ultra.pushforward (fun t => (t,n+1))
    exact ⟨_,hw,fun hn => (hw.small_iff_not_eventually _).mp hn he,
      (raw_height_iff hk hp hu.ultra (fun _ => n) ν).mpr ht⟩
  apply hB.transitive _ (s,n+1) hm
  rw [hs']
  exact hj

end InfinitaryCombinatorics.PCF
