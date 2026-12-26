import InfinitaryCombinatorics.StrongGuessing.Insertion
import InfinitaryCombinatorics.Principles.SquareTree

/-! # Classifying accumulation points after insertion

An old trace is the insertion on the corresponding old trace.
A new trace consists of the insertion on a bounded cut together
with one final interval from the row of the cutting point. In
the latter case the original order type exceeds the threshold.
-/

noncomputable section
namespace InfinitaryCombinatorics.StrongGuessing
open Set Cardinal Ordinal PcfProject
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] {κ : Cardinal.{u}}
variable {C A : X → Set X} {s t : Set X} {x y z : X}


variable {η : Ordinal.{u}} {d : X}

theorem new_interval (a : y ∈ StrictLimitPoints (pad C η s)) (no : y ∉ StrictLimitPoints s) :
    ∃ d ∈ s, y ≤ d ∧ s ∩ Iio d = s ∩ Iio y ∧
      y ∈ StrictLimitPoints (interval C η (s ∩ Iio y) d) := by
  have l : Limit y := strictLimitPoints_mono (subset_univ _) a
  obtain ⟨b,by',bd⟩ := above_marks inter_subset_right l (mt (acc_cut s le_rfl).mp no)
  have find (u) (uy : u < y) : ∃ x, u < x ∧ x < y ∧
      ∃ d ∈ s, y ≤ d ∧ x ∈ interval C η (s ∩ Iio d) d := by
    obtain ⟨x,m,t,xy⟩ := a.2 _ (max_lt uy by')
    have ⟨ux,bx⟩ := max_lt_iff.mp t
    refine ⟨x,ux,xy,?_⟩
    rcases m with n|⟨d,n,f⟩
    · exact (bx.not_ge (bd _ ⟨n,xy⟩)).elim
    refine ⟨d,n,le_of_not_gt ?_,f⟩
    exact fun dy => bx.not_ge (f.2.2.1.le.trans (bd _ ⟨n,dy⟩))
  obtain ⟨x,_,xy,d,m,h,f⟩ := find _ by'
  have eq := first_interval xy h f
  refine ⟨d,m,h,eq,l.1,?_⟩
  intro u uy
  obtain ⟨w,p,k,v,n,t,g⟩ := find _ uy
  have e := first_unique m n (eq.trans (first_interval k t g).symm)
  subst v
  exact ⟨w,by rw [← eq]; exact g,p,k⟩

theorem interval_trace {u : Set X} (c : CoherentClubs C) (h : y ≤ d)
    (a : y ∈ StrictLimitPoints (interval C η u d)) :
    Limit d ∧ C y = C d ∩ Iio y ∧ η < typeLT (C y) ∧
      interval C η u d ∩ Iio y = interval C η u y ∧
      (y = d ∨ y ∈ interval C η u d) := by
  obtain ⟨b,by'⟩ := a.1
  obtain ⟨x,m,_,xy⟩ := a.2 b by'
  have l := m.1
  have sub : interval C η u d ⊆ C d := fun _ t => t.2.1
  have old := strictLimitPoints_mono sub a
  have ly : Limit y := strictLimitPoints_mono (subset_univ _) a
  have eq : C y = C d ∩ Iio y := by
    rcases h.eq_or_lt with rfl|t
    · exact (inter_eq_self_of_subset_left (c.1 _ l).1).symm
    exact c.2 d l _ t old
  have above : η < typeLT (C y) := by
    have n : x ∈ C y := by rw [eq]; exact ⟨m.2.1,xy⟩
    refine lt_trans ?_ (position_lt n)
    rw [eq,position_cut _ xy.le]
    exact m.2.2.2.1
  refine ⟨l,eq,above,?_,?_⟩
  · ext v
    constructor
    · rintro ⟨f,k⟩
      refine ⟨ly,by rw [eq]; exact ⟨f.2.1,k⟩,k,?_,f.2.2.2.2⟩
      rw [eq,position_cut _ (show v < y from k).le]
      exact f.2.2.2.1
    intro f
    have vy := f.2.2.1
    have n := f.2.1
    rw [eq] at n
    refine ⟨⟨l,n.1,vy.trans_le h,?_,f.2.2.2.2⟩,vy⟩
    rw [← position_cut (C d) vy.le,← eq]
    exact f.2.2.2.1
  rcases h.eq_or_lt with e|t
  · exact .inl e
  exact .inr ⟨l,(c.1 d l).2.2 y t old,t,
    (above.trans_eq (congrArg (fun a : Set X => typeLT a) eq)),
    m.2.2.2.2.1,fun v n => (m.2.2.2.2.2 v n).trans xy⟩

def inserted (C : X → Set X) (η : Ordinal.{u}) (z : X) := pad C η (C z)

theorem inserted_club (c : CoherentClubs C) (l : Limit z) (η : Ordinal.{u}) :
    ClubBelow (inserted C η z) z := by
  have r := c.1 z l
  refine ⟨pad_below C η r.1,strictLimitPoints_mono subset_union_left r.2.1,?_⟩
  intro y yz a
  by_cases old : y ∈ StrictLimitPoints (C z)
  · exact .inl (r.2.2 _ yz old)
  obtain ⟨d,m,h,eq,b⟩ := new_interval a old
  rcases (interval_trace c h b).2.2.2.2 with e|n
  · exact .inl (e.symm ▸ m)
  exact .inr ⟨d,m,by rw [eq]; exact n⟩

theorem inserted_trace (c : CoherentClubs C) (l : Limit z) (yz : y ≤ z)
    (a : y ∈ StrictLimitPoints (inserted C η z)) :
    inserted C η z ∩ Iio y = inserted C η y ∨
    (η < typeLT (C y) ∧ inserted C η z ∩ Iio y =
      pad C η (C z ∩ Iio y) ∪ interval C η (C z ∩ Iio y) y) := by
  rcases yz.eq_or_lt with rfl|t
  · exact .inl (inter_eq_self_of_subset_left (inserted_club c l η).1)
  by_cases old : y ∈ StrictLimitPoints (C z)
  · left
    rw [inserted,inserted,c.2 z l y t old,pad_old _ _ old]
  obtain ⟨d,m,h,eq,b⟩ := new_interval a old
  obtain ⟨_,_,high,e,_⟩ := interval_trace c h b
  exact .inr ⟨high,by rw [inserted,pad_new m h eq,e]⟩

theorem inserted_unique (c : CoherentClubs C) (l : Limit z) (short : typeLT (C z) ≤ η) :
    SquareTraces (inserted C η) z = {inserted C η z} := by
  ext s
  constructor
  · rintro ⟨w,m,h,a,rfl⟩
    exact (inserted_trace c m h a).resolve_right (fun b => short.not_gt b.1)
  rintro (rfl : s = inserted C η z)
  have r := inserted_club c l η
  exact ⟨z,l,le_rfl,r.2.1,(inter_eq_self_of_subset_left r.1).symm⟩

theorem inserted_width (c : CoherentClubs C) (hk : ℵ₀ ≤ κ) (hi : ∀ x : X, #(Iio x) ≤ κ)
    (η : Ordinal.{u}) (y : X) : #(SquareTraces (inserted C η) y) ≤ κ := by
  have thin (x : X) (_ : Limit x) : #(SquareTraces C x) ≤ κ := by
    apply le_trans (b := 1) _ (one_lt_aleph0.le.trans hk)
    have sub : SquareTraces C x ⊆ {C x} := by
      rintro _ ⟨z,l,h,a,rfl⟩
      rcases h.eq_or_lt with rfl|t
      · exact inter_eq_self_of_subset_left (c.1 _ l).1
      exact (c.2 z l x t a).symm
    exact (mk_le_mk_of_subset sub).trans_eq (mk_singleton _)
  let f (s : Set X) := pad C η s ∪ interval C η s y
  have sub : SquareTraces (inserted C η) y ⊆ insert (inserted C η y) (f '' ClubCuts C y) := by
    rintro _ ⟨z,l,h,a,rfl⟩
    rcases inserted_trace c l h a with e|⟨_,e⟩
    · exact .inl e
    exact .inr ⟨_,⟨z,l,h,rfl⟩,e.symm⟩
  exact (mk_le_mk_of_subset sub).trans (mk_insert_le.trans
    ((add_le_add (mk_image_le.trans (cuts_thin hk hi thin y)) le_rfl).trans
      (Cardinal.add_one_eq hk).le))


end InfinitaryCombinatorics.StrongGuessing
