import InfinitaryCombinatorics.PCF.JointUltraReaders

/-!
# True cofinality on the same pair domain under arbitrary station-height couplings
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

/-- One fixed pair of tables, every genuine joint law extending the
station guard. The height need not be a function of the station; no
independence is required and neither law is required to be ultra. -/
theorem LowCutAssembly.joint_iff (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C) (hk : K.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) (hp : P.IsProper)
    (hl : (K.fubini (innerCutLaw x)).Le (P.pushforward Prod.fst)) :
    HasTrueCofinality (frame (fun p => widthAssigned k R (pairOwner q p)) P) (length τ) ↔
    HasTrueCofinality (frame (jointLow v H q) P) (length τ) := by
  have ha (p : Point δ × ℕ) : (widthAssigned k R (pairOwner q p)).IsRegular :=
    rowArray_regular hr.aleph (q p.1,aboveSlot R p.2 (q p.1))
  have hpa : P.Eventually fun p => #(Point δ × ℕ) < widthAssigned k R (pairOwner q p) :=
    P.eventually_of_forall fun p =>
      rowArray_progressive hr.aleph hr.size (q p.1,aboveSlot R p.2 (q p.1))
  have hb p := (z.joint_bounds p).1
  have hpb := z.joint_progressive hr he hl
  refine (tcf_iff_on_extensions ha hpa hp).trans
    (Iff.trans ?_ (tcf_iff_on_extensions hb hpb hp).symm)
  exact forall_congr' fun V => forall_congr' fun hv => forall_congr' fun hv' =>
    z.joint_ultra hr hk he hv (fun _ h' => hv' _ (hl _ h'))

theorem LowCutAssembly.joint_projected (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C) (hk : K.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) (hp : P.IsProper)
    (hl : (K.fubini (innerCutLaw x)).Le (P.pushforward Prod.fst)) :
    HasTrueCofinality (frame (widthAssigned k R) (P.pushforward (pairOwner q))) (length τ) ↔
    HasTrueCofinality (frame (jointLow v H q) P) (length τ) :=
  (hr.joint_upper hp q).symm.trans (z.joint_iff hr hk he hp hl)

end InfinitaryCombinatorics.PCF
