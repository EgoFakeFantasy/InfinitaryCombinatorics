import InfinitaryCombinatorics.Principles.ShelahGuessing.LocalDefs
import InfinitaryCombinatorics.Principles.ShelahGuessing.Indexing
import InfinitaryCombinatorics.Principles.ShelahGuessing.Meeting
import InfinitaryCombinatorics.Principles.ShelahGuessing.Multiples

/-! # Local guessing and a single club-indexed sequence -/

namespace InfinitaryCombinatorics.ShelahGuessing

open Set Cardinal Ordinal PcfProject
universe u
variable {χ : Cardinal.{u}}

theorem level_size (x : Level χ) : #(Iio x) ≤ χ :=
  Order.lt_succ_iff.mp (size_below x)

theorem level_cof (hχ : ℵ₀ ≤ χ) : Order.cof (Level χ) ≠ ℵ₀ :=
  cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt
    (isRegular_succ hχ) (hχ.trans_lt (Order.lt_succ _))

/-- Enumerate whole guessing rows, preserving the early index on a club. -/
theorem Pr.to_G (h : Pr (Order.succ χ) ℵ₁) : G χ := by
  classical
  obtain ⟨_,hμ,E,P,hg⟩ := h
  have hχ := aleph0_lt_aleph_one.le.trans (Order.lt_succ_iff.mp hμ)
  have hu := aleph0_lt_aleph_one.trans hμ
  let : NoMaxOrder (Level χ) := Cardinal.noMaxOrder hu.le
  let : Nonempty (Level χ) := mk_ne_zero_iff.mp
    ((aleph0_pos.trans hu).trans_eq (mk_ord_toType _).symm).ne'
  let F (x : Level χ) := if x ∈ E then P x else ∅
  have hw (x : Level χ) : #(F x) < Order.succ χ := by
    unfold F
    split
    · exact hg.width x ‹x ∈ E›
    · simp
  obtain ⟨D,C,hD,hC,hcl⟩ := enumerate_lists (isRegular_succ hχ) hu F hw
  have hacc := strictLimitPoints_isClub (level_cof hχ) hg.club.isCofinal
  refine ⟨D,C ∩ StrictLimitPoints E,hD,hC.inter (level_cof hχ) hacc,?_⟩
  intro γ hγ _ w hw hot
  obtain ⟨j,hj,hjγ,t,ht,_,he⟩ := hg.accumulation w hot γ hw.lub hγ.2
  have hjE := strictLimitPoints_subset_of_dirSupClosed hg.club.dirSupClosed hj
  obtain ⟨i,hi,rfl⟩ := hcl γ hγ.1 j hjγ t (by simpa only [F,ite_eq_left hjE] using ht)
    (hg.table j hjE t ht).2.1
  exact ⟨i,hi,he⟩

/-- A local meeting family on χ suffices to fill the open intervals.
The sequence witnessing G handles the accumulation clause. -/
theorem G.pr (hg : G χ) (hχ : ℵ₁ ≤ χ) (hh : H ℵ₁ χ) :
    Pr (Order.succ χ) ℵ₁ := by
  obtain ⟨D,C,hD,hC,hg⟩ := hg
  have hu := hχ.trans_lt (Order.lt_succ χ)
  have hk := aleph0_lt_aleph_one.le.trans hχ
  have hcf := level_cof hk
  obtain ⟨B,hB,hcl⟩ := closure_club (isRegular_succ hk)
    (aleph0_lt_aleph_one.trans hu) D (fun x => (hD x).trans_lt (aleph0_lt_aleph_one.trans hu))
  let E := (C ∩ B) ∩ multiples χ (Order.succ χ)
  have he : IsClub E :=
    (hC.inter hcf hB).inter hcf (multiples_club hk (Order.lt_succ χ))
  choose M hm hmeet using fun x : Level χ => hh.on_set (Iio x) (level_size x)
  let R (x : Level χ) := range (fun i : Iio x => D i.val ∩ Iio x)
  let F (x : Level χ) := M x ∪ R x
  have hc : ℵ₀ < (ℵ₁ : Cardinal.{u}).ord.cof :=
    aleph0_lt_aleph_one.trans_eq isRegular_aleph_one.cof_ord.symm
  have htb : Tables ℵ₁ E F := by
    refine ⟨?_,?_,?_,?_⟩
    · rintro x t (ht | ⟨i,rfl⟩)
      · exact (hmeet x).shape t ht
      · exact ⟨inter_subset_right,(mk_le_mk_of_subset inter_subset_left).trans_eq (hD _)⟩
    · intro j hj x _
      have hr : #(R x) ≤ χ := mk_range_le.trans (level_size x)
      exact (mk_union_le _ _).trans (((add_le_add (hm x) hr).trans_eq (add_eq_self hk)).trans
        hj.2.1)
    · intro j _ A ha hsize
      obtain ⟨t,ht,hhit⟩ := (hmeet j).hit _ ha hsize.ge
      exact ⟨t,Or.inl ht,hhit⟩
    intro w hw γ hs ha
    obtain ⟨hwγ,hwa,hcof⟩ := test_limit hw hc.le hs
    have hγ := strictLimitPoints_subset_of_dirSupClosed he.dirSupClosed ha
    obtain ⟨i,hi,hiw⟩ := hg γ hγ.1.1 (hcof.trans isRegular_aleph_one.cof_ord)
      w ⟨hwγ,hwa⟩ hw
    obtain ⟨x,hx,hix,hxγ⟩ := ha.2 i hi
    have hsx : D i ⊆ Iio x := hcl x hx.1.2 i hix
    exact ⟨x,hxγ,D i,Or.inr ⟨⟨i,hix⟩,inter_eq_self_of_subset_left hsx⟩,hiw.ge⟩
  exact ⟨aleph0_lt_aleph_one.le,hu,E,_,htb.guesses hc he
    (fun _ hj => ⟨hk.trans hj.2.1,hj.2.2⟩)⟩

theorem g_iff_pr (hχ : ℵ₁ ≤ χ) (hh : H ℵ₁ χ) :
    G χ ↔ Pr (Order.succ χ) ℵ₁ :=
  ⟨fun hg => hg.pr hχ hh,Pr.to_G⟩

end InfinitaryCombinatorics.ShelahGuessing
