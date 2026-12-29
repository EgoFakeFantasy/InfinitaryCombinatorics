import InfinitaryCombinatorics.PCF.PrescribedPpCuts

/-!
# Interleaving a cofinal family of cardinals with a club

At stage i, the earlier selected initial ordinals form a set of size below
the cofinality of L. Choose a club point above them and an entry of the
original family above both that point and r i. The latter condition keeps
the selected values cofinal even for an unordered original family.
-/

namespace InfinitaryCombinatorics.PCF
open Set Cardinal Ordinal
universe u

/-- Select a strictly increasing cofinal sequence of values of r. At every
stage, including limit stages, a point of D lies strictly above all earlier
selected initial ordinals and strictly below the new one. -/
theorem interleave_club {δ L : Cardinal.{u}} (hd : δ.IsRegular) (hcf : L.ord.cof = δ)
    {r : Point δ → Cardinal.{u}} (hb : ∀ i, r i < L)
    (cof : ∀ ξ < L, ∃ i, ξ < r i) {D : Set (Point L)} (club : IsClub D) :
    ∃ e : Point δ → Point δ, StrictMono (r ∘ e) ∧
      (∀ ξ < L, ∃ i, ξ < r (e i)) ∧ ∃ m : Point δ → Point L, ∀ i,
        m i ∈ D ∧ (Ordinal.ToType.mk.symm (m i)).val < (r (e i)).ord ∧
        ∀ j < i, (r (e j)).ord < (Ordinal.ToType.mk.symm (m i)).val := by
  let w (i : Point δ) : Point L :=
    Ordinal.ToType.mk ⟨(r i).ord,Cardinal.ord_lt_ord.mpr (hb i)⟩
  have small (i : Point δ) : #(Iio i) < Order.cof (Point L) := by
    refine (mk_le_mk_of_subset (Iio_subset_Iic_self : Iio i ⊆ Iic i)).trans_lt ?_
    simpa only [Point,Cardinal.lift_id,Ordinal.cof_toType,hd.cof_ord,hcf] using
      PcfProject.smallInitialSegments_ord_toType_of_isRegular hd i
  have step (i : Point δ) (v : ∀ j, j < i → Point δ) :
      ∃ k : Point δ, r i < r k ∧ ∃ m ∈ D,
        (Ordinal.ToType.mk.symm m).val < (r k).ord ∧
        ∀ j (hj : j < i), (r (v j hj)).ord < (Ordinal.ToType.mk.symm m).val := by
    let earlier (j : Iio i) := w (v j.val j.property)
    have bounded : ¬ IsCofinal (range earlier) :=
      fun h => (small i).not_ge ((Order.cof_le h).trans mk_range_le)
    obtain ⟨z,hz⟩ := not_isCofinal_iff.mp bounded
    obtain ⟨m,hm,hzm⟩ := club.isCofinal z
    have below : (Ordinal.ToType.mk.symm m).val.card < L :=
      Cardinal.lt_ord.mp (Ordinal.ToType.mk.symm m).property
    obtain ⟨k,hk⟩ := cof _ (max_lt (hb i) below)
    obtain ⟨hi,hmk⟩ := max_lt_iff.mp hk
    refine ⟨k,hi,m,hm,Cardinal.lt_ord.mpr hmk,?_⟩
    intro j hj
    have lt : earlier ⟨j,hj⟩ < m :=
      (hz _ (mem_range_self ⟨j,hj⟩)).trans_le hzm
    have ho := Ordinal.ToType.mk.symm.strictMono lt
    simpa only [earlier,w,OrderIso.symm_apply_apply] using! ho
  let e : Point δ → Point δ := wellFounded_lt.fix fun i v => (step i v).choose
  have spec (i : Point δ) : r i < r (e i) ∧ ∃ m ∈ D,
      (Ordinal.ToType.mk.symm m).val < (r (e i)).ord ∧
      ∀ j < i, (r (e j)).ord < (Ordinal.ToType.mk.symm m).val := by
    have eq : e i = (step i (fun j _ => e j)).choose := WellFounded.fix_eq _ _ _
    rw [eq]
    exact (step i (fun j _ => e j)).choose_spec
  choose m hm below above using fun i => (spec i).2
  refine ⟨e,?_,?_,m,fun i => ⟨hm i,below i,above i⟩⟩
  · intro i j hij
    exact Cardinal.ord_lt_ord.mp ((above j i hij).trans (below j))
  · intro ξ hξ
    obtain ⟨i,hi⟩ := cof ξ hξ
    exact ⟨i,hi.trans (spec i).1⟩

end InfinitaryCombinatorics.PCF
