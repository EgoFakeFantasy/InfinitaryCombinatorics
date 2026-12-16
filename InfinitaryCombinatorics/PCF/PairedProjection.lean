import InfinitaryCombinatorics.PCF.OwnerReader

/-!
# Read assigned heights via the literal paired projection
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

theorem CutRowData.paired_iff (hr : CutRowData k μ G C)
    (hu : U.IsProper) (q : Point δ → Point δ) (h : Point δ → ℕ) :
    HasTrueCofinality (frame (widthAssigned k R)
      (U.pushforward fun l => (q l,h l))) (length τ) ↔
    HasTrueCofinality (frame (fun l => widthAssigned k R (q l,h l)) U) (length τ) := by
  let p (l) := (q l,h l)
  let r (a : Point δ × ℕ) := (a.1,aboveSlot R a.2 a.1)
  have ha := rowArray_regular hr.aleph
  have hp := rowArray_progressive hr.aleph hr.size
  have hi (y : Point δ × ℕ) : #(Point δ) < rowArray k y :=
    (hr.size y.1).trans (base_lt_horizontalRow k _ _)
  exact (hr.system.readout_iff ha hp hp (hu.pushforward p) r).trans
    (hr.system.readout_iff ha hp hi hu (r ∘ p)).symm

end InfinitaryCombinatorics.PCF
