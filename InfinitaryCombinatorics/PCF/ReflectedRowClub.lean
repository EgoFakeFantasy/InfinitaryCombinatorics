import InfinitaryCombinatorics.PCF.UniformPureReflection

/-!
# Common cut laws for all finite rows below an arbitrary small cap

The trace may be stationary rather than closed. The club of
cuts and anchors can be chosen before choosing the pair i,j.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

theorem row_anchor_club (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hB : JechSystem (rowArray k) B) (hC : PcfProject.Stationary C)
    (hr : ∀ n : ℕ, ∀ τ < μ, OnSupport (fun t => finStep (k t) (n+1)) C τ →
      τ ∈ range (fun t => finStep (k t) (n+1))) :
    ∃ D : Set (Point δ), IsClub D ∧ ∀ i ∈ D, ∀ j ∈ C ∩ D, j < i →
      ∃ U, CutLaw C i U ∧ RowAnchor μ B j U := by
  obtain ⟨Y,hY,hy⟩ := club_true_rows hd hu hk hB hC
  refine ⟨Y,hY,fun i hi j hj hji => ?_⟩
  exact (hy _ hi _ hj hji).anchor (fun t => (hu.trans (hk t)).le)
    (fun t => (mk_ord_toType δ).trans_lt (hk t)) hB hr

theorem RowAnchor.at_value (h : RowAnchor μ B j U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ν))
    (hl : ν < μ) : (j,n+1) ∈ B ν :=
  h n _ hl (pairedRow_generator hk hp hB hu ht)

end InfinitaryCombinatorics.PCF
