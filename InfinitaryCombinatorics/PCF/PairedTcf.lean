import InfinitaryCombinatorics.PCF.PairedProjection

/-!
# One and the same low table for every original two-axis input
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}

/-- The low reader is fixed before choosing P. The projected equality
holds for all proper P and the cofinality equivalence also holds for
every proper lift extending the flattened law, not just a chosen sum. -/
theorem LowCutAssembly.paired_tcf (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C) (hp : P.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le (P.pushforward Prod.fst))
    (hu : U.IsProper)
    (hle : ((P.pushforward Prod.fst).fubini (innerCutLaw x)).Le U)
    (hq : U.pushforward (fun l => (q l,ownerColour x H q l)) = P) :
    HasTrueCofinality (frame (widthAssigned k R) P) (length τ) ↔
      HasTrueCofinality (frame (widthProfile v H q (ownerColour x H q)) U) (length τ) := by
  have h' := hr.paired_iff (τ := τ) (R := R) hu q (ownerColour x H q)
  rw [hq] at h'
  exact h'.trans (z.proper_capped_iff hr (hp.pushforward _) he hu hle
    (U.eventually_of_forall fun _ => min_le_right _ _))

end InfinitaryCombinatorics.PCF
