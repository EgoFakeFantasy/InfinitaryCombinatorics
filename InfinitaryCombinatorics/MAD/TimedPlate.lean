import InfinitaryCombinatorics.MAD.RealizeRows
import InfinitaryCombinatorics.PCF.TimedApproachability
import InfinitaryCombinatorics.Foundations.Representatives

/-!
# Early tables and rows of order type ω

A table supplied early need not lie below its index. Assign distinct
new indices above their tables. Closure under this assignment keeps
the indices early on a club. Countable tables can then be replaced
at their assigned positions by at most 𝔟 rows of order type ω.
-/

namespace InfinitaryCombinatorics.MADTheory.ShelahPlate
open Set Cardinal Invariants PCF
open scoped Ordinal

/-- From the original one-row principle one can read a timed list on
every eligible cut. At short indices use an arbitrary countable set. -/
theorem HasP.timedG (p : HasP) (b : boundingNumber = ℵ₁)
    (high : ℵ₁ < R0.splittingNumber) : TimedG R0.splittingNumber := by
  classical
  obtain ⟨R,below,shape,hit⟩ := p
  obtain ⟨T,size⟩ := le_mk_iff_exists_set.mp (show ℵ₀ ≤ #SIndex from
    (aleph0_lt_aleph_one.trans high).le.trans_eq (mk_ord_toType _).symm)
  let D (i : SIndex) := if (Iio i).Infinite then R i else T
  refine ⟨D,univ,?_,IsClub.univ,?_⟩
  · intro i
    unfold D
    split
    · exact (congrArg Ordinal.card (shape i ‹(Iio i).Infinite›)).trans Ordinal.card_omega0
    exact size
  intro γ _ _ X cof ord
  have test : OT X = boundingNumber.ord := by rw [b]; exact ord
  obtain ⟨i,⟨t,ht,lt⟩,many⟩ := hit X test
  have inf : (Iio i).Infinite := many.mono (inter_subset_left.trans (below i))
  have num : #(R i) = ℵ₀ :=
    (congrArg Ordinal.card (shape i inf)).trans Ordinal.card_omega0
  refine ⟨i,lt.trans (cof.1 ht),?_⟩
  rw [show D i = R i from ite_eq_left inf]
  exact le_antisymm ((mk_le_mk_of_subset inter_subset_left).trans_eq num)
    (aleph0_le_mk_set.mpr many)

/-- Only tests whose actual supremum lies on the new club are considered
here. The complementary gaps are handled by separate local schedules. -/
theorem club_rows_of_timedG (reg : R0.splittingNumber.IsRegular)
    (high : ℵ₁ < R0.splittingNumber) (g : TimedG R0.splittingNumber) :
    ∃ (C : Set SIndex) (L : SIndex → Set (Set SIndex)), IsClub C ∧
      (∀ i, #(L i) ≤ boundingNumber) ∧
      (∀ i, ∀ Z ∈ L i, Z ⊆ Iio i ∧ OT Z = ω) ∧
      ∀ γ ∈ C, Order.cof (Iio γ) = ℵ₁ →
        ∀ X, ShelahGuessing.CofinalIn X γ → OT X = (ℵ₁ : Cardinal.{0}).ord →
          ∃ i < γ, ∃ Z ∈ L i, (Z ∩ X).Infinite := by
  classical
  obtain ⟨D,C,size,club,hit⟩ := g
  have cf : Order.cof SIndex = R0.splittingNumber :=
    (Ordinal.cof_toType _).trans reg.cof_ord
  have uncount := aleph0_lt_aleph_one.trans high
  have short (i) : ¬ IsCofinal (D i) :=
    fun h => uncount.not_ge (cf.ge.trans ((Order.cof_le h).trans_eq (size i)))
  choose cut smaller using fun i => not_isCofinal_iff.mp (short i)
  have room (i) : #SIndex ≤ #(Ici (cut i)) := by
    have cof : IsCofinal (Ici (cut i)) := fun x =>
      ⟨max (cut i) x,mem_Ici.mpr (le_max_left (cut i) x),le_max_right (cut i) x⟩
    exact (mk_ord_toType _).trans_le (cf.ge.trans (Order.cof_le cof))
  obtain ⟨seat,inj,above⟩ := distinct_representatives (fun i => Ici (cut i)) room
  obtain ⟨B,hB,close⟩ := ShelahGuessing.closure_club reg uncount (fun i => {seat i})
    (fun _ => (mk_singleton _).trans_lt (one_lt_aleph0.trans uncount))
  choose Q num shape dense using fun i => countable_hit
    (le_aleph0_iff_set_countable.mp (size i).le)
  let L := Function.extend seat Q (fun _ => ∅)
  have eq (i) : L (seat i) = Q i := inj.extend_apply _ _ i
  have empty (x) (hx : x ∉ range seat) : L x = ∅ := Function.extend_apply' _ _ _ hx
  refine ⟨C ∩ B,L,club.inter (uncount.trans_eq cf.symm).ne' hB,?_,?_,?_⟩
  · intro x
    by_cases hx : x ∈ range seat
    · obtain ⟨i,rfl⟩ := hx
      rw [eq]
      exact num i
    simp [empty x hx]
  · intro x Z hZ
    by_cases hx : x ∈ range seat
    · obtain ⟨i,rfl⟩ := hx
      rw [eq] at hZ
      obtain ⟨sub,ord⟩ := shape i Z hZ
      exact ⟨fun y hy => (smaller i y (sub hy)).trans_le (above i),ord⟩
    simp [empty x hx] at hZ
  intro γ hγ hcf X co ord
  obtain ⟨i,lt,many⟩ := hit γ hγ.1 hcf X co ord
  obtain ⟨Z,hZ,inf⟩ := dense i _ inter_subset_left (aleph0_le_mk_set.mp many.ge)
  refine ⟨seat i,close γ hγ.2 i lt (mem_singleton _),Z,?_,
    inf.mono (inter_subset_inter_right _ inter_subset_right)⟩
  rw [eq]
  exact hZ

end InfinitaryCombinatorics.MADTheory.ShelahPlate
