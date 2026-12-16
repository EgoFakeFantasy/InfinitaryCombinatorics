import InfinitaryCombinatorics.PCF.ThresholdCoincidence

/-!
# The complete hierarchy of thresholds on the two original joint tables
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
  {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}
  {V' : Ideal (Point δ × ℕ)}

theorem LowCutAssembly.joint_thresholds (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C) (hk : K.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) (τ : Cardinal.{u}) :
    guardedIdeal (stationCylinder (K.fubini (innerCutLaw x)))
        (belowIdeal (fun p => widthAssigned k R (pairOwner q p)) τ) =
    guardedIdeal (stationCylinder (K.fubini (innerCutLaw x)))
        (belowIdeal (jointLow v H q) τ) := by
  let J := stationCylinder (K.fubini (innerCutLaw x))
  have ha (p : Point δ × ℕ) : (widthAssigned k R (pairOwner q p)).IsRegular :=
    rowArray_regular hr.aleph (q p.1,aboveSlot R p.2 (q p.1))
  have hp : J.Eventually fun p => #(Point δ × ℕ) < widthAssigned k R (pairOwner q p) :=
    J.eventually_of_forall fun p =>
      rowArray_progressive hr.aleph hr.size (q p.1,aboveSlot R p.2 (q p.1))
  have hj : (K.fubini (innerCutLaw x)).Le (J.pushforward Prod.fst) :=
    stationCylinder_push (fun _ h' => h')
  exact (guarded_threshold_eq_iff ha (fun p => (z.joint_bounds p).1) hp
    (z.joint_progressive hr he hj)).mpr
      (fun _ hu hl _ => z.joint_ultra hr hk he hu (stationCylinder_le.mp hl)) τ

end InfinitaryCombinatorics.PCF
