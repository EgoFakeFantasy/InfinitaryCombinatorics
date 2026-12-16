import InfinitaryCombinatorics.PCF.JointOwnerReadout

/-!
# Same-law comparison for every admissible joint ultrafilter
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

theorem CutRowData.joint_upper (hr : CutRowData k μ G C)
    (hp : P.IsProper) (q : Point δ → Point δ) :
    HasTrueCofinality (frame (fun p => widthAssigned k R (pairOwner q p)) P) (length τ) ↔
      HasTrueCofinality (frame (widthAssigned k R) (P.pushforward (pairOwner q))) (length τ) := by
  let r (p : Point δ × ℕ) := (p.1,aboveSlot R p.2 p.1)
  have ha := rowArray_regular hr.aleph
  have hprog := rowArray_progressive hr.aleph hr.size
  exact (hr.system.readout_iff ha hprog hprog hp (r ∘ pairOwner q)).trans
    (hr.system.readout_iff ha hprog hprog (hp.pushforward (pairOwner q)) r).symm

theorem LowCutAssembly.joint_ultra (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C) (hk : K.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) (hp : P.IsUltrafilterDual)
    (hl : (K.fubini (innerCutLaw x)).Le (P.pushforward Prod.fst)) :
    HasTrueCofinality (frame (fun p => widthAssigned k R (pairOwner q p)) P) (length τ) ↔
    HasTrueCofinality (frame (jointLow v H q) P) (length τ) := by
  refine (hr.joint_upper hp.1 q).trans ?_
  by_cases h : ∃ M : Point δ → ℕ, P.Eventually fun p => p.2 ≤ M (q p.1)
  · obtain ⟨M,hm⟩ := h
    exact z.joint_width hr hk he hp.1 hl hm
  have hg (M : Point δ → ℕ) : P.Eventually fun p => M (q p.1) < p.2 :=
    P.eventually_mono ((hp.eventually_or_eventually_not
      (fun p => p.2 ≤ M (q p.1))).resolve_left fun hm => h ⟨M,hm⟩) fun _ h' => not_le.mp h'
  exact (hr.joint_escape_top hp.1 hg).trans (z.joint_escape hr hk he hp.1 hl hg)

end InfinitaryCombinatorics.PCF
