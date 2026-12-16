import InfinitaryCombinatorics.PCF.SlotCoalescence

/-!
# Each genuine graph on a prescribed slice has the scheduled true code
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

theorem SlotRealization.plain (q : SlotRealization u₀ hd hu f m W)
    (h : CutRowData k μ G C) (hc : ∀ ξ < μ, ∃ i, ξ < k i)
    (w : ClubReservoir E P) (s : ULift.{u} ℕ) :
    HasTrueCofinality (frame (pairedRow k f) ((W s).fubini CutFiber.law))
      (length (slotValue u₀ s)) := by
  let V := (W s).fubini CutFiber.law
  have hv : V.IsUltrafilterDual := (q.ultra s).fubini _ fun x => (x.cut w.toClubPressure).ultra
  apply (h.top_screen (z := fun j => (j,f j+1)) (mk_ord_toType δ).le hv.1
    (w.trace_sites hd hu (q.base s) h hc) (u₀.rank s.down)).mpr
  refine V.eventually_mono (q.trace s) ?_
  intro j hj
  dsimp only
  rw [q.graph _ _ hj]
  exact u₀.screen s.down j hj

theorem SlotRealization.plain_quotient (q : SlotRealization u₀ hd hu f m W)
    (h : CutRowData k μ G C) (hc : ∀ ξ < μ, ∃ i, ξ < k i)
    (w : ClubReservoir E P) (J : Ideal (ULift.{u} ℕ)) :
    LabelQuotient (pairedRow k f) J (fun s => (W s).fubini CutFiber.law) id (slotValue u₀) := by
  have hw : #(ULift.{u} ℕ) = ℵ₀ := by simp only [mk_uLift,mk_nat,lift_aleph0]
  have hb (j) : k j < pairedRow k f j := lt_finStep_succ _ _
  refine ⟨fun j => finStep_regular (h.aleph j) _,fun j => (h.size j).trans (hb j),
    fun j => hw.trans_lt ((h.aleph j).trans_lt (hb j)),slotValue.regular u₀ h.singular,
    fun s => hw.trans_lt (h.singular.aleph0_le.trans_lt (lt_finStep_succ _ _)),?_,?_⟩
  · exact fun s => (q.ultra s).fubini _ (fun x => (x.cut w.toClubPressure).ultra)
  exact J.eventually_of_forall (q.plain h hc w)

end InfinitaryCombinatorics.PCF
