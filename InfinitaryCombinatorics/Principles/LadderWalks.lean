import InfinitaryCombinatorics.Principles.WalkRows

/-! Connect the library's ordinal ω-ladders to normalized club
sequences on the small carrier κ.ToType. The finite-cut property is
specific to these ladders. General club sequences can have limit cuts. -/
namespace InfinitaryCombinatorics
open Set Ordinal
universe u

namespace WalkRows
variable {X : Type u} [LinearOrder X]

def FiniteCuts (W : WalkRows X) : Prop :=
  ∀ ⦃i z⦄, i < z → (W.C z ∩ Iio i).Finite

theorem no_acc_of_finite_cut {s : Set X} {i : X} (fin : (s ∩ Iio i).Finite) :
    i ∉ PcfProject.StrictLimitPoints s := by
  intro h
  obtain ⟨x,hx⟩ := h.1
  obtain ⟨a,ha,_,l⟩ := h.2 x hx
  obtain ⟨m,hm,maximal⟩ := fin.exists_maximal ⟨a,ha,l⟩
  obtain ⟨y,hy,lt,yi⟩ := h.2 m hm.2
  exact lt.not_ge (maximal ⟨hy,yi⟩ lt.le)

end WalkRows

namespace CSequence
variable {κ : Ordinal.{u}} (C : CSequence κ)
noncomputable section

private theorem limit_rank (z : κ.ToType) (hz : z ∈ PcfProject.StrictLimitPoints univ) :
    Order.IsSuccLimit (typein LT.lt z) := by
  apply PcfProject.isSuccLimit_of_mem_strictLimitPoints_univ
  obtain ⟨a,ha⟩ := hz.1
  refine ⟨⟨_,(typein_lt_typein LT.lt).mpr ha⟩,fun b hb => ?_⟩
  obtain ⟨t,rfl⟩ := typein_surj LT.lt (hb.trans (typein_lt_type LT.lt z))
  obtain ⟨y,_,l,r⟩ := hz.2 t ((typein_lt_typein LT.lt).mp hb)
  exact ⟨_,mem_univ _,(typein_lt_typein LT.lt).mpr l,(typein_lt_typein LT.lt).mpr r⟩

def ladderAt (z : κ.ToType) (hz : z ∈ PcfProject.StrictLimitPoints univ) :
    Ladder (typein LT.lt z) := C ⟨_,typein_lt_self z,limit_rank z hz⟩

/-- A row is defined by ranks, so it stays in the original universe. -/
def row (z : κ.ToType) : Set κ.ToType :=
  {x | ∃ hz : z ∈ PcfProject.StrictLimitPoints univ,
    ∃ n, typein LT.lt x = (C.ladderAt z hz).seq n}

theorem finite_cut {i z : κ.ToType} (l : i < z) : (C.row z ∩ Iio i).Finite := by
  by_cases h : z ∈ PcfProject.StrictLimitPoints univ
  · let L := C.ladderAt z h
    obtain ⟨k,hk⟩ := L.eventually_above ((typein_lt_typein LT.lt).mpr l)
    refine ((finite_Iio k).image L.seq).preimage
      (typein_injective LT.lt).injOn |>.subset ?_
    rintro x ⟨⟨_,n,e⟩,lt⟩
    refine ⟨n,?_,e.symm⟩
    exact lt_of_not_ge fun ge =>
      ((typein_lt_typein LT.lt).mpr lt).not_ge ((hk n ge).le.trans_eq e.symm)
  simp [row,h]

theorem club (z : κ.ToType) (hz : z ∈ PcfProject.StrictLimitPoints univ) :
    ClubBelow (C.row z) z := by
  refine ⟨?_,⟨hz.1,?_⟩,fun y lt acc =>
    (WalkRows.no_acc_of_finite_cut (C.finite_cut lt) acc).elim⟩
  · rintro x ⟨h,n,e⟩
    exact (typein_lt_typein LT.lt).mp (e.trans_lt ((C.ladderAt z h).below n))
  intro i l
  obtain ⟨n,hi⟩ := (C.ladderAt z hz).cofinal _ ((typein_lt_typein LT.lt).mpr l)
  have below := (C.ladderAt z hz).below n
  obtain ⟨x,e⟩ := typein_surj LT.lt (below.trans (typein_lt_type LT.lt z))
  exact ⟨x,⟨hz,n,e⟩,(typein_lt_typein LT.lt).mp (hi.trans_eq e.symm),
    (typein_lt_typein LT.lt).mp (e.trans_lt below)⟩

def toClubSequence : ClubSequence κ.ToType := ClubSequence.ofLimits C.row C.club

theorem toClubSequence_limit {z : κ.ToType} (hz : z ∈ PcfProject.StrictLimitPoints univ) :
    C.toClubSequence.C z = C.row z := by
  rw [toClubSequence,ClubSequence.ofLimits_apply,ite_eq_left hz]

theorem finiteCuts : C.toClubSequence.toWalkRows.FiniteCuts := by
  intro i z l
  change (C.toClubSequence.C z ∩ Iio i).Finite
  rw [toClubSequence,ClubSequence.ofLimits_apply]
  split
  · exact C.finite_cut l
  have empty : ClubSequence.predecessors z ∩ Iio i = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ m => (show _ < i from m.2).not_ge (m.1.2 i l)
  rw [empty]
  exact finite_empty

end
end CSequence
end InfinitaryCombinatorics
