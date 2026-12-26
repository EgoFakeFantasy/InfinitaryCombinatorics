import InfinitaryCombinatorics.Principles.Square
import InfinitaryCombinatorics.PCF.CoherentApproach

/-! # Selecting coherent subclubs

At each row choose some marks. If they are cofinal, close the marks.
Otherwise retain the tail strictly above all of them. Coherence of
the marks at the old accumulation points suffices. This version
handles rows of countable cofinality as well.
-/

namespace InfinitaryCombinatorics.StrongGuessing
open Set Cardinal Ordinal PcfProject
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] {κ : Cardinal.{u}}
variable {C A : X → Set X} {s t : Set X} {x y z : X}


abbrev Limit (x : X) := x ∈ StrictLimitPoints (univ : Set X)

structure SquareRows (κ : Cardinal.{u}) (C : X → Set X) : Prop where
  clubs : CoherentClubs C
  short : ∀ z, Limit z → typeLT (C z) ≤ κ.ord

structure Marks (C A : X → Set X) : Prop where
  sub : ∀ z, Limit z → A z ⊆ C z
  trace : ∀ z, Limit z → ∀ y < z, y ∈ StrictLimitPoints (C z) → A y = A z ∩ Iio y

theorem type_mono (a : s ⊆ t) : typeLT s ≤ typeLT t :=
  type_le_iff'.mpr ⟨⟨⟨Set.inclusion a,Set.inclusion_injective a⟩,Iff.rfl⟩⟩

omit [WellFoundedLT X] in
theorem cut_cut (s : Set X) (h : x ≤ y) : (s ∩ Iio y) ∩ Iio x = s ∩ Iio x := by
  rw [inter_assoc,inter_eq_self_of_subset_right (Iio_subset_Iio h)]

omit [WellFoundedLT X] in
theorem acc_cut (s : Set X) (h : x ≤ y) :
    x ∈ StrictLimitPoints (s ∩ Iio y) ↔ x ∈ StrictLimitPoints s := by
  refine ⟨fun a => strictLimitPoints_mono inter_subset_left a,fun a => ⟨a.1,?_⟩⟩
  intro v l
  obtain ⟨w,m,i,j⟩ := a.2 _ l
  exact ⟨w,⟨m,j.trans_le h⟩,i,j⟩

omit [WellFoundedLT X] in
theorem above_marks (sub : t ⊆ Iio z) (l : Limit z) (a : z ∉ StrictLimitPoints t) :
    ∃ y < z, ∀ x ∈ t, x ≤ y := by
  have no : ¬ ∀ y < z, ∃ x ∈ t, y < x ∧ x < z := fun h => a ⟨l.1,h⟩
  push Not at no
  obtain ⟨y,b,p⟩ := no
  exact ⟨y,b,fun x m => le_of_not_gt fun d => (p _ m d).not_gt (sub m)⟩

open scoped Classical in
noncomputable def trim (C A : X → Set X) (z : X) : Set X :=
  if z ∈ StrictLimitPoints (A z) then PCF.closeRow (A z) z
  else {x ∈ C z | ∀ t ∈ A z, t < x}

omit [WellFoundedLT X] in
theorem Marks.subset (m : Marks C A) (c : CoherentClubs C) (l : Limit z) :
    trim C A z ⊆ C z := by
  rw [trim]
  split
  · rintro y ⟨a,h⟩
    exact a.elim (fun b => m.sub z l b)
      (fun b => (c.1 _ l).2.2 y h (strictLimitPoints_mono (m.sub _ l) b))
  exact fun _ a => a.1

omit [WellFoundedLT X] in
theorem Marks.club (m : Marks C A) (c : CoherentClubs C) (l : Limit z) :
    ClubBelow (trim C A z) z := by
  have r := c.1 _ l
  have sub := (m.sub _ l).trans r.1
  refine ⟨(m.subset c l).trans r.1,?_⟩
  rw [trim]
  split
  · rename_i co
    exact ⟨strictLimitPoints_mono (show A z ⊆ PCF.closeRow (A z) z from
      fun _ h => ⟨Or.inl h,sub h⟩) co,fun _ lt h => ⟨Or.inr (PCF.closeRow_limit h),lt⟩⟩
  rename_i no
  obtain ⟨v,vz,h⟩ := above_marks sub l no
  refine ⟨⟨l.1,?_⟩,?_⟩
  · intro x xz
    obtain ⟨y,b,u,w⟩ := r.2.1.2 _ (max_lt xz vz)
    exact ⟨y,⟨b,fun _ e => (h _ e).trans_lt ((max_lt_iff.mp u).2)⟩,(max_lt_iff.mp u).1,w⟩
  intro y yz a
  obtain ⟨x,xm⟩ := a.1
  obtain ⟨u,b,_,uy⟩ := a.2 x xm
  exact ⟨r.2.2 y yz (strictLimitPoints_mono (Set.sep_subset _ _) a),
    fun w h => (b.2 w h).trans uy⟩

omit [WellFoundedLT X] in
theorem Marks.invariant (m : Marks C A) (c : CoherentClubs C) (l : Limit z)
    (yz : y < z) (a : y ∈ StrictLimitPoints (trim C A z)) :
    (y ∈ StrictLimitPoints (A y) ↔ z ∈ StrictLimitPoints (A z)) ∧
      (z ∉ StrictLimitPoints (A z) → A y = A z) := by
  have old := strictLimitPoints_mono (m.subset c l) a
  rw [m.trace _ l y yz old]
  by_cases h : z ∈ StrictLimitPoints (A z)
  · rw [trim,ite_eq_left h] at a
    exact ⟨iff_of_true ((acc_cut _ le_rfl).mpr (PCF.closeRow_limit a)) h,fun n => (n h).elim⟩
  rw [trim,ite_eq_right h] at a
  obtain ⟨x,xm⟩ := a.1
  obtain ⟨u,b,_,uy⟩ := a.2 _ xm
  have sub : A z ⊆ Iio y := fun _ t => (b.2 _ t).trans uy
  rw [inter_eq_self_of_subset_left sub]
  refine ⟨iff_of_false ?_ h,fun _ => rfl⟩
  intro hy
  obtain ⟨v,t,uv,_⟩ := hy.2 _ uy
  exact (b.2 _ t).not_ge uv.le

omit [WellFoundedLT X] in
theorem Marks.coherent (m : Marks C A) (c : CoherentClubs C) : CoherentClubs (trim C A) := by
  refine ⟨fun _ l => m.club c l,?_⟩
  intro z l y yz a
  obtain ⟨same,tail⟩ := m.invariant c l yz a
  have old := strictLimitPoints_mono (m.subset c l) a
  by_cases h : z ∈ StrictLimitPoints (A z)
  · rw [trim,ite_eq_left (same.mpr h),trim,ite_eq_left h,m.trace _ l _ yz old,PCF.closeRow_cut _ yz]
  rw [trim,ite_eq_right (mt same.mp h),trim,ite_eq_right h,tail h,c.2 _ l _ yz old]
  ext x
  simp only [mem_ofPred_eq,mem_inter_iff,and_assoc,and_left_comm,and_comm]

theorem Marks.square (m : Marks C A) (c : SquareRows κ C) : SquareRows κ (trim C A) :=
  ⟨m.coherent c.clubs,fun _ l => (type_mono (m.subset c.clubs l)).trans (c.short _ l)⟩

end InfinitaryCombinatorics.StrongGuessing
