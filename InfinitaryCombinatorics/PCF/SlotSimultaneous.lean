import InfinitaryCombinatorics.PCF.FreeSlotBound

/-!
# One honest cofinite scale and the same value on all four products
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

  {T S : Set (Point δ)} {j : Point δ} {r b : ℕ} {X : Type u} {L : Ideal X}
  {z : X → Point δ × ℕ} {f : Point δ → ℕ} {ρ : Cardinal.{u}}
  {hd : δ.IsRegular} {hu : ℵ₀ < δ} {u₀ : SlotMenu G μ E a}
  {W : ULift.{u} ℕ → Ideal (CutFiber P)} {J : Ideal (ULift.{u} ℕ)}
  {s : ULift.{u} ℕ}

theorem SlotRealization.cofinite (z₀ : SlotRealization u₀ hd hu f m W)
    (h : CutRowData k μ G C) (hc : ∀ ξ < μ, ∃ i, ξ < k i)
    (w : ClubReservoir E P) (q : TracePlateau k μ G E d)
    (p₀ : AboveGlobalOmega k μ E hd hu) (ha : d ≤ a)
    (hJ : J.IsProper) (hl : (heightFr univ).Le J) :
    HasTrueCofinality (frame (slotValue u₀) J) (length (Order.succ (omegaStep μ))) := by
  have hw : #(ULift.{u} ℕ) = ℵ₀ := by simp only [mk_uLift,mk_nat,lift_aleph0]
  refine (tcf_iff_on_extensions (slotValue.regular u₀ h.singular)
    (J.eventually_of_forall (fun s => hw.trans_lt
      (h.singular.aleph0_le.trans_lt (lt_finStep_succ _ _)))) hJ).mpr ?_
  intro L hL hm
  exact z₀.free h hc w q p₀ ha (freeHeights_of_extends (Z := univ) hL (fun _ h' => hm _ (hl _ h')))

theorem SlotRealization.simultaneous (z₀ : SlotRealization u₀ hd hu f m W)
    (h : CutRowData k μ G C) (hc : ∀ ξ < μ, ∃ i, ξ < k i)
    (w : ClubReservoir E P) (q : TracePlateau k μ G E d)
    (p₀ : AboveGlobalOmega k μ E hd hu) (ha : d ≤ a)
    (t : AddressTable k μ D p) (hD : IsClub D)
    (hJ : J.IsProper) (hl : (heightFr univ).Le J) :
    let K := J.fubini W
    let V := K.fubini CutFiber.law
    let L := K.pushforward (fun x => p x (m x))
    let θ := Order.succ (omegaStep μ)
    HasTrueCofinality (frame (horizontalRow k 0) V) (length θ) ∧
    HasTrueCofinality (frame (pairedRow k f) V) (length θ) ∧
    HasTrueCofinality (frame (addressValue k μ) L) (length θ) ∧
    HasTrueCofinality (frame (slotValue u₀) J) (length θ) := by
  have ht := z₀.cofinite h hc w q p₀ ha hJ hl
  have he := z₀.transport h hc w t hD hJ (Order.succ (omegaStep μ))
  exact ⟨p₀.total h hc q ((z₀.plain_quotient h hc w J).proper hJ) (z₀.source_le w J),
    he.1.mpr ht,he.2.mpr ht,ht⟩

end InfinitaryCombinatorics.PCF
