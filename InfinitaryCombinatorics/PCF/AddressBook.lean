import InfinitaryCombinatorics.PCF.SourceBand

/-!
# Common alphabet of actual positive row addresses and top finite labels
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}

abbrev AddressBook (δ : Cardinal.{u}) := (Point δ × ℕ) ⊕ ULift.{u} ℕ

noncomputable section

def addressValue (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u}) :
    AddressBook δ → Cardinal.{u} :=
  Sum.elim (fun t => finStep (k t.1) (t.2+1)) (fun r => finStep μ (r.down+1))

end

theorem CutRowData.book_size (h : CutRowData k μ G C) :
    #(AddressBook δ) ≤ δ := by
  simp only [AddressBook,mk_sum,mk_uLift,mk_nat,lift_aleph0,lift_id]
  exact (add_le_add h.pair_small h.uncountable.le).trans_eq (add_eq_self h.uncountable.le)

theorem CutRowData.book_regular (h : CutRowData k μ G C) (z : AddressBook δ) :
    (addressValue k μ z).IsRegular := by
  rcases z with t|r
  · exact finStep_regular (h.aleph t.1) t.2
  exact finStep_regular h.singular.aleph0_le r.down

theorem CutRowData.book_large (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (z : AddressBook δ) : δ < addressValue k μ z := by
  rcases z with t|r
  · exact (h.large t.1).trans (lt_finStep_succ _ _)
  let i := (point_nonempty hd).some
  exact ((h.large i).trans (h.below i)).trans (lt_finStep_succ _ _)

end InfinitaryCombinatorics.PCF
