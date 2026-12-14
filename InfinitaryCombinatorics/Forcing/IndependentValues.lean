import InfinitaryCombinatorics.Forcing.SubsetSchedule
import InfinitaryCombinatorics.Forcing.IndependentExtension
import InfinitaryCombinatorics.Forcing.CohenSplitting
import InfinitaryCombinatorics.Forcing.RandomSeparation
import Mathlib.Data.Set.Finite.Lemmas

/-! If 𝔯 reaches the number of local representatives, construct a maximal
independent family by recursion on the initial ordinal. No regularity
of the size is required. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Independent
variable {B : Type} [CompleteBooleanAlgebra B] {κ : Cardinal}

section Stages
variable {J : Type} [LinearOrder J] (f : J → ℕ → B)

def stage (i : J) := insert (f i) (range fun j : Set.Iio i => f j)

theorem of_stages (S : Set J) (h : ∀ i ∈ S, Free (stage f i)) :
    Free (f '' S) := by
  rintro _ ⟨p,q,hp,hq,d,rfl⟩
  let D : Set (ℕ → B) := ↑p ∪ ↑q
  have small : D.Finite := p.finite_toSet.union q.finite_toSet
  obtain ⟨T,sub,fin,e⟩ := (Set.exists_subset_image_finite_and (f := f) (s := S)
    (p := fun U => D = U)).mp ⟨D,union_subset hp hq,small,rfl⟩
  rcases T.eq_empty_or_nonempty with empty | ne
  · rw [empty,image_empty] at e
    have ep : p = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun _ hx =>
      (show _ ∈ (∅ : Set (ℕ → B)) from e ▸ (show _ ∈ D from Or.inl hx)).elim
    have eq : q = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun _ hx =>
      (show _ ∈ (∅ : Set (ℕ → B)) from e ▸ (show _ ∈ D from Or.inr hx)).elim
    subst p; subst q
    exact fun k => top_unique (le_iSup_of_le k (le_iSup_of_le le_rfl (by simp [combo])))
  obtain ⟨i,hi,top⟩ := Set.exists_max_image T id fin ne
  have l : D ⊆ stage f i := by
    rw [e]
    rintro _ ⟨j,hj,rfl⟩
    rcases (show j ≤ i from top j hj).eq_or_lt with rfl | lt
    · exact mem_insert _ _
    exact Or.inr ⟨⟨j,lt⟩,rfl⟩
  exact h i (sub hi) _ ⟨p,q,subset_union_left.trans l,subset_union_right.trans l,d,rfl⟩

end Stages

theorem exists_maxIndependent_scheduled
    (r : BoundingValue InfiniteName (fun _ => True) (splits (B := B)) κ)
    (unc : ℵ₀ < κ) (schedule : SubsetSchedule (B := B) (fun _ => True) κ) :
    ∃ F : Set (ℕ → B), #F ≤ κ ∧ MaxIndependent F := by
  classical
  let J := κ.ord.ToType
  have size : #J = κ := mk_ord_toType _
  obtain ⟨target,_,read⟩ := schedule
  have step (i : J) (v : ∀ j : J, j < i → ℕ → B) :
      let F := range fun j : Set.Iio i => v j j.property
      ∃ w, Free F → Free (insert w F) ∧
        (⨅ a ∈ Cells (insert w F), splits a (target i)) = ⊥ := by
    have sm : #(Set.Iio i) < κ :=
      (mk_Iio_lt i (by rw [size]; exact (Ordinal.type_toType _).symm)).trans_eq size
    exact extend r unc (mk_range_le.trans_lt sm) _
  let f : J → ℕ → B := wellFounded_lt.fix fun i v => (step i v).choose
  have each (i : J) : Free (range fun j : Set.Iio i => f j) →
      Free (stage f i) ∧ (⨅ a ∈ Cells (stage f i), splits a (target i)) = ⊥ := by
    have eq : f i = (step i fun j _ => f j).choose := wellFounded_lt.fix_eq _ i
    unfold stage
    rw [eq]
    exact (step i fun j _ => f j).choose_spec
  have before (i : J) : Free (range fun j : Set.Iio i => f j) := by
    refine wellFounded_lt.induction (C := fun x : J => Free (range fun j : Set.Iio x => f j))
      i (fun x ih => ?_)
    exact (congrArg Free (image_eq_range f (Set.Iio x))).mp
      (of_stages f (Set.Iio x) (fun j hj => (each j (ih j (Set.mem_Iio.mp hj))).1))
  have all : Free (range f) := by
    rw [← image_univ]
    exact of_stages f _ fun j _ => (each j (before j)).1
  refine ⟨range f,mk_range_le.trans_eq size,all,fun s => ?_⟩
  refine schedule_test read (fun x => ⨅ a ∈ Cells (range f), splits a x) ?_ s trivial (fun i => ?_)
  · intro q x y eq
    exact AgreeOn.meet fun a => AgreeOn.meet fun _ =>
      AgreeOn.splitting (v := a) (w := a) (fun n => AgreeOn.refl q (a n)) eq
  have sub : stage f i ⊆ range f := by
    rintro _ (rfl | ⟨j,rfl⟩)
    · exact mem_range_self _
    exact mem_range_self _
  refine bot_unique (le_trans ?_ (each i (before i)).2.le)
  exact le_iInf fun a => le_iInf fun ha =>
    (iInf_le _ a).trans (iInf_le _ (cells_mono sub ha))

theorem exists_maxIndependent
    (r : BoundingValue InfiniteName (fun _ => True) (splits (B := B)) κ)
    (unc : ℵ₀ < κ) (cnt : #(ℕ → B) ≤ κ) :
    ∃ F : Set (ℕ → B), #F ≤ κ ∧ MaxIndependent F :=
  exists_maxIndependent_scheduled r unc
    (SubsetSchedule.of_global cnt ⟨⊤,trivial⟩)

def IndependenceValue (B : Type) [CompleteBooleanAlgebra B] (κ : Cardinal) :=
  (∃ F : Set (ℕ → B), #F ≤ κ ∧ MaxIndependent F) ∧
  ∀ F : Set (ℕ → B), #F < κ → Free F → ∃ s, ∀ a ∈ Cells F, splits a s = ⊤

theorem value_of_schedule
    (r : BoundingValue InfiniteName (fun _ => True) (splits (B := B)) κ)
    (unc : ℵ₀ < κ) (schedule : SubsetSchedule (B := B) (fun _ => True) κ) : IndependenceValue B κ := by
  refine ⟨exists_maxIndependent_scheduled r unc schedule,fun F small free => ?_⟩
  obtain ⟨s,_,hs⟩ := r.2 (Cells F) ((count F).trans_lt (max_lt unc small))
    (fun a => a.val) (fun a => free _ a.property)
  exact ⟨s,fun a ha => hs ⟨a,ha⟩⟩

theorem value_of_reaping
    (r : BoundingValue InfiniteName (fun _ => True) (splits (B := B)) κ)
    (unc : ℵ₀ < κ) (cnt : #(ℕ → B) ≤ κ) : IndependenceValue B κ :=
  value_of_schedule r unc (SubsetSchedule.of_global cnt ⟨⊤,trivial⟩)

end Independent

variable {I : Type}

theorem Cohen.independence (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I) :
    Independent.IndependenceValue (Cohen.Algebra I) #I :=
  Independent.value_of_reaping (Cohen.reaping big pow) (aleph0_lt_aleph_one.trans_le big)
    (count_sequences (Cohen.size (aleph0_lt_aleph_one.le.trans big) pow) pow)

theorem Random.Product.independence (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I) :
    Independent.IndependenceValue (Random.Product.Algebra I) #I :=
  Independent.value_of_reaping (Random.Product.reaping big pow) (aleph0_lt_aleph_one.trans_le big)
    (Random.Product.continuum big pow).2

end InfinitaryCombinatorics.Forcing
