import InfinitaryCombinatorics.PCF.OwnerHeightRead

/-!
# Forward comparison on every actual refinement, before choosing the owner height
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C S E : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d : ℕ}
  {V : Point δ → Ideal (Point δ)} {q y : Point δ → Point δ}
  {r : Point δ → ℕ} {i j : Point δ}

/-- A true value fixed on the original owner law persists on
the projection, and bounds every actual readout on the lifted row
up to the ambient cutoff. -/
theorem OrderedGap.ordered (w : OrderedGap k μ G C E d y q V)
    (ha : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hG : JechSystem (rowArray k) G) (hj : J.IsProper) (he : J.Eventually E)
    (hu : U.IsProper) (hle : (J.fubini V).Le U)
    (ht : HasTrueCofinality (frame (fun j => horizontalRow k (r j) j) J) (length ν)) :
    HasTrueCofinality (frame (fun j => horizontalRow k (r j) j)
      (U.pushforward q)) (length ν) ∧
    (∀ τ, HasTrueCofinality (frame (fun l => horizontalRow k (r (q l)) l) U)
      (length τ) → min ν μ ≤ τ) ∧
    (ν ≤ μ → (HasTrueCofinality (frame (fun l => horizontalRow k (r (q l)) l) U)
      (length ν) ↔ U.Eventually fun l => (l,r (q l)) ∈ G ν)) := by
  have hi (p : Point δ × ℕ) : #(Point δ) < rowArray k p :=
    (hp p.1).trans (base_lt_horizontalRow k p.2 p.1)
  have hp' := (w.refine hj he hle).1
  have hz := hG.readout_iff (τ := ν) (rowArray_regular ha) (rowArray_progressive ha hp)
    hi (hu.pushforward q) (fun j => (j,r j))
  obtain ⟨hm,hn⟩ := (hG.readout_iff (rowArray_regular ha) (rowArray_progressive ha hp)
    hi hj (fun j => (j,r j))).mp ht
  have h := hz.mpr ⟨hp' _ hm,fun x hx => hp' _ (hn x hx)⟩
  exact ⟨h,fun _ => w.owner_compare (r := r) ha hp hw hG he hu hle h,
    w.common_iff (r := r) ha hp hw hG he hu hle h⟩

end InfinitaryCombinatorics.PCF
