import InfinitaryCombinatorics.MAD.MdTrials
import InfinitaryCombinatorics.MAD.BlockExtension

/-!
# A final segment answers each positive block family

The requests are indexed by families of finite sets, not by responses
on finite subfamilies of the eventual MAD. A request positive for the
final ideal stays positive at every earlier stage. At stage i all
requests j ≤ i are considered, even for singular continuum.
-/
namespace InfinitaryCombinatorics.MADTheory.MdSeed
open Set Cardinal Invariants SetIdeal BlockExtension
variable {A : Set (Set ℕ)}

private theorem schedule_blocks :
    ∃ Y : CIndex → Set (Set ℕ), ∀ F : Set (Set ℕ),
      (∀ s ∈ F, s.Finite) → ∃ j, Y j = F := by
  classical
  obtain ⟨q,hq⟩ := continuum_schedule (Set (Finset ℕ))
    (by simp only [mk_set,mk_finset_of_infinite,mk_nat,two_power_aleph0,le_refl])
  refine ⟨fun i => (fun t : Finset ℕ => (t : Set ℕ)) '' q i,fun F h => ?_⟩
  obtain ⟨j,hj⟩ := hq {t | (t : Set ℕ) ∈ F}
  refine ⟨j,?_⟩
  change (fun t : Finset ℕ => (t : Set ℕ)) '' q j = F
  rw [hj]
  ext s
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ht
  · intro hs
    exact ⟨(h _ hs).toFinset,by simp [hs],(h _ hs).coe_toFinset⟩

private def Good (Y : CIndex → Set (Set ℕ)) (i : CIndex)
    (B : Set (Set ℕ)) (x : Set ℕ) : Prop :=
  x.Infinite ∧ x ∈ Orthogonal B ∧ ∀ j ≤ i,
    FinPositive (generatedIdeal B) (Y j) → Accepts x (Y j)

private theorem choose_next (pc : 𝔠 ≤ pseudoIntersectionNumber)
    (Y : CIndex → Set (Set ℕ)) (i : CIndex) (B : Set (Set ℕ)) :
    ∃ x, R0.AlmostDisjoint B → #B < 𝔠 → Good Y i B x := by
  by_cases he : R0.AlmostDisjoint B ∧ #B < 𝔠
  · have hi : #(Iic i) < 𝔠 := by
      rw [show Iic i = insert i (Iio i) by
        ext j; change j ≤ i ↔ j = i ∨ j < i; exact le_iff_eq_or_lt]
      exact mk_insert_le.trans_lt (add_lt_of_lt aleph0_lt_continuum.le
        (lt_ord.mp (Ordinal.typein_lt_self i)) (one_lt_aleph0.trans aleph0_lt_continuum))
    letI : Nonempty (Iic i) := ⟨⟨i,mem_Iic.mpr le_rfl⟩⟩
    obtain ⟨x,hx,ho,ok⟩ := simultaneous he.1 (he.2.trans_le pc) (hi.trans_le pc)
      (fun j : Iic i => Y j.val)
    exact ⟨x,fun _ _ => ⟨hx,ho,fun j hj => ok ⟨j,hj⟩⟩⟩
  exact ⟨∅,fun h s => (he ⟨h,s⟩).elim⟩

theorem tail_blocks (pc : 𝔠 ≤ pseudoIntersectionNumber)
    (ha : R0.AlmostDisjoint A) (hc : #A < 𝔠) :
    ∃ D, A ⊆ D ∧ R0.AlmostDisjoint D ∧ #D = 𝔠 ∧
      ∀ F, FinPositive (generatedIdeal D) F → #{a : D | ¬ Accepts a.val F} < 𝔠 := by
  classical
  obtain ⟨Y,hY⟩ := schedule_blocks
  let f : CIndex → Set ℕ := wellFounded_lt.fix fun i v =>
    (choose_next pc Y i (A ∪ range fun j : Iio i => v j.val j.property)).choose
  have ok (i : CIndex) :
      ADFamily (insert (f i) (before A f i)) ∧ Good Y i (before A f i) (f i) := by
    refine wellFounded_lt.induction (C := fun j =>
      ADFamily (insert (f j) (before A f j)) ∧ Good Y j (before A f j) (f j)) i ?_
    intro i ih
    have had : R0.AlmostDisjoint (before A f i) :=
      ⟨ha.1.mono subset_union_left,
        ad_past f ha.2 (Iio i) (fun j hj => (ih j (mem_Iio.mp hj)).1)⟩
    have e : f i = (choose_next pc Y i (before A f i)).choose := by
      rw [before,image_eq_range]
      exact WellFounded.fix_eq _ _ _
    have step := (choose_next pc Y i (before A f i)).choose_spec had (before_card hc f i)
    rw [← e] at step
    exact ⟨ad_insert_orthogonal had.2 step.1 step.2.1,step⟩
  have inj : Function.Injective f := by
    have ne (i j) (h : i < j) : f i ≠ f j := by
      intro e
      have hf := (ok j).2.2.1 (f i) (Or.inr (mem_image_of_mem f h))
      rw [e,inter_self] at hf
      exact (ok j).2.1 hf
    intro i j he
    exact le_antisymm (le_of_not_gt (fun h => ne _ _ h he.symm))
      (le_of_not_gt fun h => ne _ _ h he)
  let D := A ∪ range f
  have had : ADFamily D := by
    simpa only [image_univ] using ad_past f ha.2 Set.univ (fun i _ => (ok i).1)
  refine ⟨D,subset_union_left,⟨ha.1.mono subset_union_left,had⟩,?_,fun F hF => ?_⟩
  · refine le_antisymm ?_ ?_
    · simpa only [mk_set,mk_nat,two_power_aleph0] using mk_set_le D
    · have e : #(range f) = 𝔠 := (mk_range_eq f inj).trans (mk_ord_toType _)
      exact e.symm.le.trans (mk_le_mk_of_subset subset_union_right)
  obtain ⟨j,rfl⟩ := hY F (fun s hs => (hF.1 s hs).1)
  have bound (a : D) (h : ¬ Accepts a.val (Y j)) : a.val ∈ before A f j := by
    rcases a with ⟨a,ha' | ⟨i,rfl⟩⟩
    · exact Or.inl ha'
    rcases lt_or_ge i j with l | l
    · exact Or.inr (mem_image_of_mem _ l)
    exact (h ((ok i).2.2.2 j l ⟨hF.1,fun b hb =>
      hF.2 b (ideal_grow (before_subset A f i) hb)⟩)).elim
  let g : {a : D | ¬ Accepts a.val (Y j)} → before A f j :=
    fun a => ⟨a.val.val,bound _ a.property⟩
  exact (mk_le_of_injective (f := g) (fun _ _ e =>
    Subtype.ext (Subtype.ext (congrArg (fun x : before A f j => x.val) e)))).trans_lt (before_card hc f j)

end InfinitaryCombinatorics.MADTheory.MdSeed
