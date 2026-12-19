import InfinitaryCombinatorics.MAD.StationarySelectors
import InfinitaryCombinatorics.Principles.Splitting
import InfinitaryCombinatorics.Invariants.CountableSplitting
import InfinitaryCombinatorics.MAD.FinIntersectionLower

/-!
# Stationary bookkeeping for the fin-intersection tests

Corral–Rodrigues, arXiv:2309.03405, Theorem 10. We use the partition
from the Ulam matrix. At the stationary stages tagged by the empty set
we also meet the positive finite requests of all earlier tests. Every
finite list uses the mark fixed at the stage of its own block test.
-/

namespace InfinitaryCombinatorics.MADTheory.TraceTest
open Set Cardinal BlockExtension
open scoped Ordinal

abbrev Index := (ℵ₁ : Cardinal.{0}).ord.ToType

theorem initial (i : Index) : (Iic i).Countable := by
  apply le_aleph0_iff_set_countable.mp
  rw [← Order.lt_succ_iff,succ_aleph0]
  exact (mk_Iic_lt i (by rw [mk_ord_toType,Ordinal.type_toType])
    (by rw [mk_ord_toType]; exact aleph0_lt_aleph_one.le)).trans_eq (mk_ord_toType _)

structure Agenda where
  tag : Index → Set ℕ
  test : Index → FinSequence ℕ
  target : Index → ℕ → Set ℕ
  frequent : ∀ S, Stationary {i | tag i = S}
  tests : Function.Surjective test
  targets : Function.Surjective target

theorem agenda_of_ch (ch : (𝔠 : Cardinal.{0}) = ℵ₁) : Nonempty Agenda := by
  classical
  have size : #Index = ℵ₁ := mk_ord_toType _
  have hI : Infinite Index :=
    infinite_iff.mpr (aleph0_lt_aleph_one.le.trans size.ge)
  have hu : Stationary (univ : Set Index) := by
    intro K hK
    obtain ⟨i⟩ := (inferInstance : Nonempty Index)
    obtain ⟨j,hj,_⟩ := hK.isCofinal i
    exact ⟨j,mem_univ _,hj⟩
  obtain ⟨s,hs,hd,he⟩ := Stationary.split_successor (κ := ℵ₀) le_rfl
    (by rw [succ_aleph0,Ordinal.type_toType]) hu
  have cover (i : Index) : ∃ j, i ∈ s j :=
    mem_iUnion.mp (show i ∈ ⋃ j, s j by rw [he]; exact mem_univ _)
  choose tag ht using cover
  obtain ⟨e⟩ := Cardinal.eq.mp (show #Index = #(Set ℕ) by
    rw [size,← ch,mk_set,mk_nat,two_power_aleph0])
  obtain ⟨r⟩ := Cardinal.eq.mp (show #Index = #CIndex from
    size.trans (ch.symm.trans (mk_ord_toType _).symm))
  obtain ⟨d,hd'⟩ := BlockExtension.schedule
  obtain ⟨q,hq⟩ := continuum_schedule (ℕ → Set ℕ) (by
    simp only [mk_arrow,mk_set,mk_nat,lift_id,two_power_aleph0,continuum_power_aleph0,le_refl])
  refine ⟨⟨fun i => e (tag i),fun i => (d (r i)).1,q ∘ r,?_,?_,hq.comp r.surjective⟩⟩
  · intro S
    obtain ⟨j,rfl⟩ := e.surjective S
    apply (hs j).mono
    intro i hi
    exact congrArg e (show tag i = j from
      by_contradiction fun ne => disjoint_left.mp (hd ne) (ht i) hi)
  intro D
  obtain ⟨i,hi⟩ := (hd'.comp r.surjective) (D,∅)
  exact ⟨i,congrArg Prod.fst hi⟩

namespace Agenda

variable (q : Agenda)

/-- A simultaneous homogeneous set, for all the predecessors of one test. -/
noncomputable def mark (f : Index → Set ℕ) (j : Index) : Set ℕ :=
  (exists_unsplit_of_countable (R0.trace (q.test j) '' (f '' Iio j))
    (((initial j).mono Iio_subset_Iic_self).image f |>.image _)).choose

theorem mark_spec (f : Index → Set ℕ) (j : Index) :
    (q.mark f j).Infinite ∧
      ∀ b ∈ f '' Iio j, ¬ R0.Splits (R0.trace (q.test j) b) (q.mark f j) := by
  have h := (exists_unsplit_of_countable (R0.trace (q.test j) '' (f '' Iio j))
    (((initial j).mono Iio_subset_Iic_self).image f |>.image _)).choose_spec
  exact ⟨h.1,fun b hb => h.2 _ (mem_image_of_mem _ hb)⟩

noncomputable def bill (f : Index → Set ℕ) (j : Index) (F : Set (Set ℕ)) : Set ℕ :=
  blockUnion (q.test j) (rows (q.test j) (q.mark f j) F)

noncomputable def requests (f : Index → Set ℕ) (i : Index) : Set (Set ℕ) :=
  (⋃ j ∈ Iic i, range (q.target j)) ∪
    ⋃ j ∈ Iic i, q.bill f j '' {F | F.Finite ∧ F ⊆ f '' Iio i}

theorem count_requests (f : Index → Set ℕ) (i : Index) : (q.requests f i).Countable :=
  ((initial i).biUnion (fun j _ => countable_range (q.target j))).union
    ((initial i).biUnion fun _ _ =>
      (countable_setOf_finite_subset (((initial i).mono Iio_subset_Iic_self).image f)).image _)

theorem past_eq {f g : Index → Set ℕ} {i : Index} (h : EqOn f g (Iio i)) :
    f '' Iio i = g '' Iio i := by
  ext x
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨j,hj,(h hj).symm⟩
  rintro ⟨j,hj,rfl⟩
  exact ⟨j,hj,h hj⟩

theorem requests_eq {f g : Index → Set ℕ} {i : Index} (h : EqOn f g (Iio i)) :
    q.requests f i = q.requests g i := by
  unfold requests
  rw [past_eq h]
  congr 1
  apply iUnion_congr
  intro j
  apply iUnion_congr
  intro hj
  have hp := past_eq (h.mono (Iio_subset_Iio (show j ≤ i from hj)))
  have he : q.mark f j = q.mark g j := by
    unfold mark
    simp only [hp]
  unfold bill
  rw [he]

/-- A stage realizes an exact trace, or pays all positive requests. -/
structure Paid (C : FinSequence ℕ) (f : Index → Set ℕ) (i : Index) (a : Set ℕ) : Prop where
  infi : a.Infinite
  orth : a ∈ Orthogonal (f '' Iio i)
  thin : Thin C a
  realize : (q.tag i).Infinite → R0.trace C a = q.tag i
  meets : q.tag i = ∅ → ∀ X ∈ q.requests f i, ¬ InIdeal (f '' Iio i) X → (X ∩ a).Infinite

variable {q} {C : FinSequence ℕ} {f g : Index → Set ℕ} {i : Index} {a : Set ℕ}

theorem Paid.transport (h : q.Paid C f i a) (e : EqOn f g (Iio i)) : q.Paid C g i a := by
  refine ⟨h.infi,?_,h.thin,h.realize,?_⟩
  · rw [← past_eq e]
    exact h.orth
  rw [← q.requests_eq e,← past_eq e]
  exact h.meets

theorem paid_ad {S : Set Index} (h : ∀ j ∈ S, q.Paid C f j (f j)) :
    ADFamily (f '' S) := by
  refine ⟨forall_mem_image.mpr (fun i hi => (h i hi).infi),?_⟩
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ ne
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [inter_comm]
    exact (h j hj).orth _ (mem_image_of_mem _ hij)
  · exact (ne rfl).elim
  exact (h i hi).orth _ (mem_image_of_mem _ hji)

theorem one_step (q : Agenda) (hw : Wide C) (i : Index) (f : Index → Set ℕ)
    (ha : ADFamily (f '' Iio i)) (ht : ∀ b ∈ f '' Iio i, Thin C b) :
    ∃ a, q.Paid C f i a := by
  have ct := ((initial i).mono Iio_subset_Iic_self).image f
  by_cases h : (q.tag i).Infinite
  · obtain ⟨b,hb,ho,thin,e⟩ := TraceTest.realize hw ht ct (q.tag i) h
    exact ⟨b,hb,ho,thin,fun _ => e,fun he => (h (he.symm ▸ finite_empty)).elim⟩
  obtain ⟨b,hb,ho,thin,m⟩ := diagonal hw ha ht ct (q.count_requests f i)
  exact ⟨b,hb,ho,thin,fun hi => (h hi).elim,fun _ => m⟩

theorem run (q : Agenda) (hw : Wide C) :
    ∃ f : Index → Set ℕ, ∀ i, q.Paid C f i (f i) := by
  classical
  let past (i : Index) (v : Iio i → Set ℕ) (j : Index) := if h : j < i then v ⟨j,h⟩ else ∅
  have pick (i : Index) (g : Index → Set ℕ) : ∃ a, ADFamily (g '' Iio i) →
      (∀ b ∈ g '' Iio i, Thin C b) → q.Paid C g i a := by
    by_cases h : ADFamily (g '' Iio i) ∧ (∀ b ∈ g '' Iio i, Thin C b)
    · obtain ⟨a,ha⟩ := q.one_step hw i g h.1 h.2
      exact ⟨a,fun _ _ => ha⟩
    exact ⟨∅,fun ha ht => (h ⟨ha,ht⟩).elim⟩
  let f : Index → Set ℕ := wellFounded_lt.fix fun i v =>
    (pick i (past i (fun j => v j.val j.property))).choose
  refine ⟨f,fun i => ?_⟩
  refine wellFounded_lt.induction (C := fun i => q.Paid C f i (f i)) i ?_
  intro i ih
  let g := past i (fun j => f j.val)
  have he : EqOn g f (Iio i) := by
    intro j hj
    exact dif_pos (show j < i from hj)
  have eq : f i = (pick i g).choose := WellFounded.fix_eq _ _ _
  have ha : ADFamily (g '' Iio i) := by rw [past_eq he]; exact paid_ad (fun j hj => ih j hj)
  have ht : ∀ b ∈ g '' Iio i, Thin C b := by
    rw [past_eq he]
    exact forall_mem_image.mpr fun j hj => (ih j hj).thin
  rw [eq]
  exact ((pick i g).choose_spec ha ht).transport he

end Agenda
end InfinitaryCombinatorics.MADTheory.TraceTest
