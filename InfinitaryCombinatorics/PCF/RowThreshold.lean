import InfinitaryCombinatorics.PCF.SwitchedRows

/-!
# One intrinsic minimum of the actual fixed row values
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}

def lateValues (c : ℕ → Cardinal.{u}) : Set Cardinal.{u} :=
  {ξ | ∃ L : Ideal (ULift.{u} ℕ), FreeHeights L ∧
    HasTrueCofinality (frame (fun n => c (n.down+1)) L) (length ξ)}

theorem FirstGapLadder.late_regular (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (n : ULift.{u} ℕ) : (c (n.down+1)).IsRegular :=
  true_length_regular (fun j => rowArray_regular h.aleph (j,aboveSlot a (n.down+1) j))
    (Ideal.finiteSet_isProper.pushforward e) (p.actual (n.down+1))

theorem FirstGapLadder.late_width (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (n : ULift.{u} ℕ) : #(ULift.{u} ℕ) < c (n.down+1) := by
  rw [mk_uLift,mk_nat,lift_aleph0]
  exact ((h.aleph t).trans_lt (lt_finStep_succ _ _)).trans_le (p.lower _)

theorem FirstGapLadder.late_minimum (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) : ∃ σ, IsLeast (lateValues c) σ := by
  have hp : (heightFr.{u} univ).IsProper :=
    heightFr_proper (fun n => ⟨n,mem_univ _,le_rfl⟩)
  obtain ⟨D,hd,hl⟩ := exists_ultrafilterDual_ideal_extending _ hp
  obtain ⟨ξ,_,ht⟩ := ultra_tcf_indexed (p.late_regular h) hd
  obtain ⟨η,hη,hmin⟩ := Cardinal.lt_wf.has_min (lateValues c)
    ⟨ξ,D,freeHeights_of_extends hd hl,ht⟩
  exact ⟨η,hη,fun x hx => le_of_not_gt (hmin x hx)⟩

/-- All late readings transfer to the rectangle over *each* prescribed
station ideal. In general this inclusion need not be an equality. -/
theorem FirstGapLadder.late_subset (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hj : K.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) :
    lateValues c ⊆ rectangleValues k K := by
  rintro ξ ⟨L,hl,ht⟩
  obtain ⟨W,hw,hw'⟩ := exists_ultrafilterDual_ideal_extending _ hj
  let V (_ : ULift.{u} ℕ) := W
  have hv (n) : (V n).IsUltrafilterDual := hw
  exact ⟨_,hl.ultra.fubini _ (switchedRows.ultra hv a),
    hl.switched (fun _ => hw') a,p.switched_read h hl ht hv (fun _ => Ideal.le_trans he hw')⟩

end InfinitaryCombinatorics.PCF
