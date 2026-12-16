import InfinitaryCombinatorics.PCF.SlotReadings

/-!
# Each actual address product on a slice has that same true code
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

theorem SlotRealization.raw (q : SlotRealization u₀ hd hu f m W)
    (h : CutRowData k μ G C) (hc : ∀ ξ < μ, ∃ i, ξ < k i)
    (w : ClubReservoir E P) (s : ULift.{u} ℕ) :
    HasTrueCofinality (frame (rowArray k) ((W s).fubini (selectedRowLaw m)))
      (length (slotValue u₀ s)) := by
  have e : (Ideal.excludePoint s).fubini W = W s :=
    Ideal.ext fun S => Ideal.excludePoint_eventually_iff s (fun t => (W t).Small S)
  have he : ((W s).fubini CutFiber.law).pushforward (fun j => (j,f j+1)) =
      (W s).fubini (selectedRowLaw m) := by
    have hx := q.push (Ideal.excludePoint s)
    rw [e] at hx
    exact hx
  rw [← he]
  exact (readout_tcf_iff (fun j => (j,f j+1)) (rowArray_regular h.aleph)
    (fun t => (h.size t.1).trans (base_lt_horizontalRow k t.2 t.1))
    ((q.ultra s).fubini _ (fun x => (x.cut w.toClubPressure).ultra)) _).mpr
      (q.plain h hc w s)

theorem SlotRealization.address_quotient (q : SlotRealization u₀ hd hu f m W)
    (h : CutRowData k μ G C) (hc : ∀ ξ < μ, ∃ i, ξ < k i)
    (w : ClubReservoir E P) (t : AddressTable k μ D p) (hD : IsClub D)
    (J : Ideal (ULift.{u} ℕ)) :
    LabelQuotient (addressValue k μ) J
      (fun s => (W s).pushforward fun x => p x (m x)) id (slotValue u₀) := by
  have hw : #(ULift.{u} ℕ) = ℵ₀ := by simp only [mk_uLift,mk_nat,lift_aleph0]
  refine ⟨h.book_regular,fun y => h.book_size.trans_lt (h.book_large hd y),
    fun y => hw.trans_lt (hu.trans (h.book_large hd y)),slotValue.regular u₀ h.singular,
    fun s => hw.trans_lt (h.singular.aleph0_le.trans_lt (lt_finStep_succ _ _)),
    fun s => (q.ultra s).pushforward _,J.eventually_of_forall ?_⟩
  intro s
  exact (((t.moving hD w.toClubPressure h hd m).extend
    (q.base s)).proper_iff (q.ultra s).1).mp (q.raw h hc w s)

end InfinitaryCombinatorics.PCF
