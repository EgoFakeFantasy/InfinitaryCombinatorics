import InfinitaryCombinatorics.Forcing.Random

/-! Measurable representatives in the Boolean completion of random
forcing. Countable unions become joins and complementation agrees with
Boolean negation. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Random
open MeasureTheory
open scoped ENNReal

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

noncomputable def value (μ : Measure X) (s : Set X) : Completion (Poset μ) :=
  ⨆ p : Poset μ, ⨆ _ : p.val ⊆ s, cone p

variable {s t : Set X}

theorem under {p : Poset μ} (h : p.val ⊆ s) : cone p ≤ value μ s :=
  le_iSup_of_le p (le_iSup_of_le h le_rfl)

theorem value_mono (h : s ⊆ t) : value μ s ≤ value μ t :=
  iSup_le fun _ => iSup_le fun sub => under (sub.trans h)

theorem value_cone (p : Poset μ) : value μ p.val = cone p :=
  le_antisymm (iSup_le fun _ => iSup_le fun sub => cone_mono sub) (under Subset.rfl)

theorem value_bot (h : MeasurableSet s) : value μ s = ⊥ ↔ μ s = 0 := by
  constructor
  · intro e
    by_contra ne
    let p : Poset μ := ⟨s,h,ne⟩
    exact cone_pos p ((value_cone p).symm.trans e)
  intro e
  exact bot_unique (iSup_le fun p => iSup_le fun sub =>
    (p.property.2 (measure_mono_null sub e)).elim)

theorem value_top (μ : Measure X) : value μ univ = ⊤ := by
  have zero : (value μ univ)ᶜ = ⊥ := by
    refine cone_dense.detect ?_
    rintro _ ⟨p,rfl⟩ l
    exact cone_pos p (bot_unique ((le_inf (under (subset_univ _)) l).trans inf_compl_eq_bot.le))
  exact compl_eq_bot.mp zero

theorem value_union {J : Type*} [Countable J] {a : J → Set X}
    (ha : ∀ j, MeasurableSet (a j)) : value μ (⋃ j, a j) = ⨆ j, value μ (a j) := by
  refine le_antisymm (iSup_le fun p => iSup_le fun sub =>
    cone_le_iSup_iff.mpr fun q qp => ?_) (iSup_le fun j => value_mono (subset_iUnion a j))
  have large : ∃ j, μ (q.val ∩ a j) ≠ 0 := by
    by_contra! none
    apply q.property.2
    refine measure_mono_null ?_ (measure_iUnion_null none)
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (sub (qp hx))
    exact mem_iUnion.mpr ⟨j,hx,hj⟩
  obtain ⟨j,pos⟩ := large
  exact ⟨⟨_,q.property.1.inter (ha j),pos⟩,inter_subset_left,j,under inter_subset_right⟩

theorem value_compl (h : MeasurableSet s) : value μ sᶜ = (value μ s)ᶜ := by
  apply eq_compl_iff_isCompl.mpr
  refine IsCompl.of_eq ?_ ?_
  · by_contra ne
    unfold value at ne
    obtain ⟨q,hq⟩ := positive_inf_join ne
    obtain ⟨sq,pos⟩ := positive_inf_join hq
    rw [inf_comm] at pos
    obtain ⟨p,hp⟩ := positive_inf_join pos
    obtain ⟨sp,hit⟩ := positive_inf_join hp
    exact compatible.mp (cone_compat.mp hit)
      (measure_mono_null (fun _ hx => (sp hx.2 (sq hx.1)).elim) (measure_empty (μ := μ)))
  have e := value_union (μ := μ) (a := fun b : Bool => if b then sᶜ else s)
    (by intro b; cases b <;> simp [h,h.compl])
  have all : (⋃ b : Bool, if b then sᶜ else s) = Set.univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ s
    · exact mem_iUnion.mpr ⟨false,by simpa using hx⟩
    exact mem_iUnion.mpr ⟨true,by simpa using hx⟩
  rw [all,value_top] at e
  simpa [iSup_bool_eq] using e.symm

theorem value_le (hs : MeasurableSet s) (ht : MeasurableSet t) :
    value μ s ≤ value μ t ↔ μ (s \ t) = 0 := by
  constructor
  · intro l
    apply (value_bot (hs.diff ht)).mp
    exact bot_unique ((le_inf ((value_mono diff_subset).trans l)
      ((value_mono (show s \ t ⊆ tᶜ from fun _ h => h.2)).trans_eq (value_compl ht))).trans
        inf_compl_eq_bot.le)
  intro e
  refine iSup_le fun p => iSup_le fun sub => ?_
  unfold value
  refine cone_le_iSup_iff.mpr fun q qp => ?_
  have pos : μ (q.val ∩ t) ≠ 0 := by
    intro z
    apply q.property.2
    refine measure_mono_null ?_ (measure_union_null z e)
    intro x hx
    by_cases xt : x ∈ t
    · exact Or.inl ⟨hx,xt⟩
    exact Or.inr ⟨sub (qp hx),xt⟩
  let r : Poset μ := ⟨_,q.property.1.inter ht,pos⟩
  exact ⟨r,inter_subset_left,r,le_iSup_of_le (show r.val ⊆ t from inter_subset_right) le_rfl⟩

theorem representative [IsFiniteMeasure μ] (b : Completion (Poset μ)) :
    ∃ s, MeasurableSet s ∧ value μ s = b := by
  obtain ⟨A,c,_,sub,e⟩ := (ccc μ).read b
  letI := c.to_subtype
  have m (p : A) := p.val.property.1
  refine ⟨_,MeasurableSet.iUnion m,(value_union m).trans (le_antisymm ?_ ?_)⟩
  · exact iSup_le fun p => (value_cone p.val).le.trans (sub _ p.property)
  exact e.le.trans (iSup_le fun p => iSup_le fun hp =>
    le_iSup_of_le (⟨p,hp⟩ : A) (value_cone p).ge)

end Random

end InfinitaryCombinatorics.Forcing
