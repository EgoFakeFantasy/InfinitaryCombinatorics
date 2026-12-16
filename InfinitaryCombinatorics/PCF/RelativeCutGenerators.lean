import InfinitaryCombinatorics.PCF.SlotLocalization

/-!
# High and low generators agree below the same threshold modulo one station exception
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

/-- The generators may have been chosen independently on the two
tables. There is a single exceptional set of stations for their entire
symmetric difference, including all the height coordinates. -/
theorem LowCutAssembly.joint_generators {B F : Set (Point δ × ℕ)}
    (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C) (hk : K.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hb : Generates (fun p => widthAssigned k R (pairOwner q p)) τ B)
    (hf : Generates (jointLow v H q) τ F) :
    ∃ E : Set (Point δ), (K.fubini (innerCutLaw x)).Small E ∧
      (belowIdeal (fun p => widthAssigned k R (pairOwner q p)) τ).Small
        (fun p => (p ∈ B \ F ∨ p ∈ F \ B) ∧ p.1 ∉ E) ∧
      (belowIdeal (jointLow v H q) τ).Small
        (fun p => (p ∈ B \ F ∨ p ∈ F \ B) ∧ p.1 ∉ E) := by
  let J := stationCylinder (K.fubini (innerCutLaw x))
  let a (p) := widthAssigned k R (pairOwner q p)
  let b := jointLow v H q
  have eq (ρ) : guardedIdeal J (belowIdeal a ρ) = guardedIdeal J (belowIdeal b ρ) :=
    z.joint_thresholds hr hk he ρ
  have hB : (guardedIdeal J (belowIdeal a (Order.succ τ))).Small B :=
    ⟨_,J.empty_small, (belowIdeal a _).subset_small hb.small fun _ h => h.1⟩
  have hF : (guardedIdeal J (belowIdeal b (Order.succ τ))).Small F :=
    ⟨_,J.empty_small, (belowIdeal b _).subset_small hf.small fun _ h => h.1⟩
  rw [eq] at hB
  rw [← eq] at hF
  have h₁ := (hf.guarded J B).mp hB
  have h₂ := (hb.guarded J F).mp hF
  rw [← eq] at h₁
  have hs := (guardedIdeal J (belowIdeal a τ)).union_small h₁ h₂
  obtain ⟨E,hE,he'⟩ := cylinder_guard_small.mp hs
  rw [eq] at hs
  obtain ⟨W,hW,hw'⟩ := cylinder_guard_small.mp hs
  refine ⟨E ∪ W,(K.fubini (innerCutLaw x)).union_small hE hW,?_,?_⟩
  · exact (belowIdeal a τ).subset_small he' fun _ h => ⟨h.1,fun h' => h.2 (Or.inl h')⟩
  exact (belowIdeal b τ).subset_small hw' fun _ h => ⟨h.1,fun h' => h.2 (Or.inr h')⟩

/-- An actual system on the high table induces generators for the
entire guarded threshold hierarchy of the unmodified low table.
No existence of ordinary generators on the exceptional region is used. -/
theorem LowCutAssembly.joint_system (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C) (hk : K.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) :
    ∃ B, JechSystem (fun p => widthAssigned k R (pairOwner q p)) B ∧
      ∀ τ (Y : Set (Point δ × ℕ)),
      (guardedIdeal (stationCylinder (K.fubini (innerCutLaw x)))
        (belowIdeal (jointLow v H q) (Order.succ τ))).Small Y ↔
      (guardedIdeal (stationCylinder (K.fubini (innerCutLaw x)))
        (belowIdeal (jointLow v H q) τ)).Small (Y \ B τ : Set (Point δ × ℕ)) := by
  have ha (p : Point δ × ℕ) : (widthAssigned k R (pairOwner q p)).IsRegular :=
    rowArray_regular hr.aleph (q p.1,aboveSlot R p.2 (q p.1))
  have hp (p : Point δ × ℕ) : #(Point δ × ℕ) < widthAssigned k R (pairOwner q p) :=
    rowArray_progressive hr.aleph hr.size (q p.1,aboveSlot R p.2 (q p.1))
  obtain ⟨B,hB⟩ := jech_9_5 ha hp
  refine ⟨B,hB,?_⟩
  intro ξ Y
  rw [← z.joint_thresholds hr hk he,← z.joint_thresholds hr hk he]
  exact (hB.generates ξ).guarded _ _

end InfinitaryCombinatorics.PCF
