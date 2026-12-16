import InfinitaryCombinatorics.PCF.UnitFibre

/-!
# The original two-axis assignment and the low selector on the same domain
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

noncomputable section

/-- The entire graph still uses the given original station and
height. Nothing here selects a fixed representative per station. -/
def widthAssigned (k : Point δ → Cardinal.{u}) (R : ℕ) (p : Point δ × ℕ) : Cardinal.{u} :=
  horizontalRow k (aboveSlot R p.2 p.1) p.1

def widthProfile (v : Point δ → ℕ → Point δ → Cardinal.{u})
    (H : Point δ → Point δ → ℕ) (q : Point δ → Point δ) (h : Point δ → ℕ)
    (l : Point δ) : Cardinal.{u} :=
  cutProfile (v (q l)) (H (q l)) (h l) l

end

theorem LowCutAssembly.pair_iff (z : LowCutAssembly k S i R e x v H q)
    (hk : ∀ j, ℵ₀ ≤ k j) (hj : K.IsProper) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hu : U.IsProper) (hle : (K.fubini (innerCutLaw x)).Le U)
    (hm : U.Eventually fun l => h l ≤ M (q l)) :
    HasTrueCofinality (frame (widthAssigned k R) (U.pushforward fun l => (q l,h l))) (length τ) ↔
      HasTrueCofinality (frame (widthProfile v H q h) U) (length τ) := by
  have ha (p : Point δ × ℕ) : (widthAssigned k R p).IsRegular :=
    rowArray_regular hk (p.1,aboveSlot R p.2 p.1)
  exact (z.split hj he).width_tcf
    (B := fun r => cutSubstitute v H q (fun _ => r)) hu hle hm ha
    (fun r l => (z.bound (fun _ => r) l).1)
    (fun j hj r => z.inner (fun _ => r) j hj)

theorem LowCutAssembly.extension_iff (z : LowCutAssembly k S i R e x v H q)
    (hk : ∀ j, ℵ₀ ≤ k j) (hj : K.IsProper) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hu : U.IsProper) (hle : (K.fubini (innerCutLaw x)).Le U)
    (h : Point δ → ℕ) :
    HasTrueCofinality
      (frame (fun j => horizontalRow k (aboveSlot R (h j) j) j) (U.pushforward q)) (length τ) ↔
      HasTrueCofinality (frame (cutSubstitute v H q h) U) (length τ) :=
  (z.split hj he).extension_iff hu hle
    (fun j => rowArray_regular hk (j,aboveSlot R (h j) j)) (fun l => (z.bound h l).1) (z.inner h)

end InfinitaryCombinatorics.PCF
