import InfinitaryCombinatorics.MAD.AlephPlanks

/-!
# A parallel schedule at every finite aleph

Each index may carry up to 𝔟 rows. On a successor plank the
local schedule handles concentrated sets. One additional row per
index pays for an infinite initial sample of any nonconcentrated
set. An injection, rather than a simultaneous enumeration indexed
by points of the original target, assigns these extra rows.
-/
namespace InfinitaryCombinatorics.MADTheory.ShelahPlate
open Set Cardinal Invariants
open scoped Ordinal

def Parallel (Y : Set SIndex) : Prop :=
  ∃ L : SIndex → Set (Set SIndex), (∀ i ∈ Y, #(L i) ≤ boundingNumber) ∧
    (∀ i ∈ Y, ∀ Z ∈ L i, Z ⊆ Iio i ∧ OT Z = ω) ∧
    ∀ X ⊆ Y, boundingNumber ≤ #X →
      ∃ i ∈ Y, (∃ t ∈ X, i < t) ∧ ∃ Z ∈ L i, (Z ∩ X).Infinite

variable {κ : Cardinal.{0}} {Y : Set SIndex}

theorem parallel_base (n : ℕ) (b : boundingNumber = ℵ_ (n : Ordinal))
    (a : InitialOrder Y (ℵ_ (n : Ordinal))) : Parallel Y := by
  have h (i : SIndex) := finite_aleph_hit n
    ((mk_le_mk_of_subset (inter_subset_left (s := Y) (t := Iio i))).trans_eq a.1) b.le
  choose L small row dense using h
  refine ⟨L,fun i _ => (small i).trans_eq b.symm,
    fun i _ Z m => ⟨(row i Z m).1.trans inter_subset_right,(row i Z m).2⟩,?_⟩
  intro X x v
  obtain ⟨z,u,w,r⟩ := initial_sample v
  obtain ⟨Z,k,t⟩ := dense z _ (inter_subset_inter_left _ x) w
  refine ⟨z,x u,?_,Z,k,t.mono (inter_subset_inter_right _ inter_subset_left)⟩
  by_contra! p
  have d : X ⊆ insert z (X ∩ Iio z) := by
    intro i l
    rcases (p i l).eq_or_lt with e | e
    · exact Or.inl e
    exact Or.inr ⟨l,e⟩
  exact v.not_gt (((mk_le_mk_of_subset d).trans mk_insert_le).trans_lt
    (add_lt_of_lt aleph0_lt_boundingNumber.le r (one_lt_aleph0.trans aleph0_lt_boundingNumber)))

theorem deal_masks (n : ℕ) (b : boundingNumber ≤ ℵ_ (n : Ordinal))
    (a : InitialOrder Y (Order.succ (ℵ_ (n : Ordinal))))
    (P : Planks Y (ℵ_ (n : Ordinal))) (j : P.roots) :
    ∃ L : SIndex → Set (Set SIndex), (∀ i, #(L i) ≤ 1) ∧
      (∀ i ∈ P.slab j.val, ∀ Z ∈ L i, Z ⊆ Iio i ∧ OT Z = ω) ∧
      ∀ V ⊆ Y ∩ Iio j.val, V.Infinite →
        ∃ i ∈ P.slab j.val, ∃ Z ∈ L i, (Z ∩ V).Infinite := by
  obtain ⟨Q,q,g,h⟩ := finite_aleph_hit n
    (Order.lt_succ_iff.mp (a.2 _ (P.mem _ j.property))) b
  obtain ⟨e⟩ := (show Nonempty (Q ↪ P.slab j.val) from q.trans_eq (P.full _ j.property).1.symm)
  let L := fun i => {Z | ∃ t : Q, (e t).val = i ∧ t.val = Z}
  refine ⟨L,fun i => ?_,?_,?_⟩
  · apply mk_le_one_iff_set_subsingleton.mpr
    rintro _ ⟨t,d,rfl⟩ _ ⟨u,v,rfl⟩
    exact congrArg Subtype.val (e.injective (Subtype.ext (d.trans v.symm)))
  · rintro i m _ ⟨t,d,rfl⟩
    exact ⟨(g _ t.property).1.trans (inter_subset_right.trans
      (Iio_subset_Iio (P.ge _ j.property i m))),(g _ t.property).2⟩
  intro V v l
  obtain ⟨Z,z,f⟩ := h V v l
  exact ⟨(e ⟨Z,z⟩).val,(e ⟨Z,z⟩).property,Z,⟨⟨Z,z⟩,rfl,rfl⟩,f⟩

theorem parallel_step (n : ℕ) (b : boundingNumber ≤ ℵ_ (n : Ordinal))
    (a : InitialOrder Y (Order.succ (ℵ_ (n : Ordinal))))
    (ih : ∀ W, InitialOrder W (ℵ_ (n : Ordinal)) → Parallel W) :
    Parallel Y := by
  classical
  obtain ⟨P⟩ := planks_exist (aleph0_le_aleph _) a
  choose Q c m h using fun i : P.roots => ih _ (P.full _ i.property)
  choose R d g u using fun i : P.roots => deal_masks n b a P i
  have atRoot (x : Y) : ∃ i : P.roots, x.val ∈ P.slab i.val := by
    obtain ⟨i,r,v⟩ := P.cover _ x.property
    exact ⟨⟨i,r⟩,v⟩
  choose j hj using atRoot
  let L := fun x => if e : x ∈ Y then Q (j ⟨x,e⟩) x ∪ R (j ⟨x,e⟩) x else ∅
  have eq (i : P.roots) (x) (v : x ∈ P.slab i.val) : L x = Q i x ∪ R i x := by
    have k := P.sub _ i.property v
    have t : j ⟨x,k⟩ = i :=
      Subtype.ext (P.unique (j ⟨x,k⟩).property i.property (hj ⟨x,k⟩) v)
    simp [L,k,t]
  refine ⟨L,?_,?_,?_⟩
  · intro x v
    rw [eq _ x (hj ⟨x,v⟩)]
    exact (mk_union_le _ _).trans ((add_le_add (c _ x (hj ⟨x,v⟩)) (d _ x)).trans_eq
      (Cardinal.add_eq_left aleph0_lt_boundingNumber.le
        (one_lt_aleph0.trans aleph0_lt_boundingNumber).le))
  · intro x v Z z
    rw [eq _ x (hj ⟨x,v⟩)] at z
    exact z.elim (m _ x (hj ⟨x,v⟩) Z) (g _ x (hj ⟨x,v⟩) Z)
  intro X x r
  by_cases many : ∃ i ∈ P.roots, boundingNumber ≤ #↥(X ∩ P.slab i)
  · obtain ⟨i,y,k⟩ := many
    obtain ⟨t,v,⟨a,w,z⟩,Z,l,p⟩ := h ⟨i,y⟩ _ inter_subset_right k
    exact ⟨t,P.sub i y v,⟨a,w.1,z⟩,Z,by rw [eq ⟨i,y⟩ t v]; exact Or.inl l,
      p.mono (inter_subset_inter_right _ inter_subset_left)⟩
  push Not at many
  obtain ⟨i,y,k,w,e,l⟩ := successor_bracket P x r many
  obtain ⟨t,v,Z,z,p⟩ := u ⟨i,y⟩ _ (inter_subset_inter_left _ x) k
  exact ⟨t,P.sub i y v,⟨w,e,l t v⟩,Z,by rw [eq ⟨i,y⟩ t v]; exact Or.inr z,
    p.mono (inter_subset_inter_right _ inter_subset_left)⟩

theorem finite_parallel (n : ℕ) (b : boundingNumber ≤ ℵ_ (n : Ordinal))
    (a : InitialOrder Y (ℵ_ (n : Ordinal))) : Parallel Y := by
  induction n generalizing Y with
  | zero =>
    rw [Nat.cast_zero,aleph_zero] at b
    exact (aleph0_lt_boundingNumber.not_ge b).elim
  | succ n ih =>
    rcases b.eq_or_lt with e | h
    · exact parallel_base _ e a
    rw [Nat.cast_succ,← succ_aleph] at h a
    have l := Order.lt_succ_iff.mp h
    exact parallel_step n l a fun _ t => ih l t

end InfinitaryCombinatorics.MADTheory.ShelahPlate
