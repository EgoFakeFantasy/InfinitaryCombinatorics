import InfinitaryCombinatorics.MAD.DiamondCoding

/-!
# Recursion using only the predicted cutoffs

The family is chosen independently of the eventual test. A fresh
infinite orthogonal set is adjoined to each window, so even a finite
window does not require a separate case and its obligations survive.
-/

namespace InfinitaryCombinatorics.MADTheory.Parametrized

open Set SetIdeal Cardinal Invariants

variable {A D : Set (Set ℕ)} {R : Rel}

def Prepared (R : Rel) (D : Set (Set ℕ)) : Prop :=
  ∀ X : Table, ∃ (u : History) (g : Seq),
    range u ⊆ D ∧ R (cost u X) g ∧ ∃ a ∈ D, Window u g ⊆ a

theorem extend_window (u : History) (g : Seq) :
    ∃ b, Window u g ⊆ b ∧ (R0.AlmostDisjoint (range u) →
      ADFamily (insert b (range u))) := by
  by_cases ha : R0.AlmostDisjoint (range u)
  · have size : #(range u) < almostDisjointnessNumber :=
      (le_aleph0_iff_set_countable.mpr (countable_range u)).trans_lt
        (aleph0_lt_boundingNumber.trans_le boundingNumber_le_almostDisjointnessNumber)
    obtain ⟨a,_,hi,ho⟩ := small_escape ha.2 (ideal_proper_of_infinite_ad ha) size
    refine ⟨Window u g ∪ a,subset_union_left,fun _ => ad_insert_orthogonal ha.2
      (hi.mono subset_union_right) ?_⟩
    intro s hs
    rw [union_inter_distrib_right]
    exact (window_orthogonal g s hs).union (ho s hs)
  exact ⟨Window u g,Subset.rfl,fun h => (ha h).elim⟩

theorem prepare (h : Diamond R) (ha : R0.AlmostDisjoint A) (hc : A.Countable) :
    ∃ D, A ⊆ D ∧ R0.AlmostDisjoint D ∧ #D ≤ ℵ₁ ∧ Prepared R D := by
  obtain ⟨d,hd⟩ := listings ha.1.nonempty hc
  obtain ⟨g,hg⟩ := predict_cost h d
  let f : Index → Set ℕ := wellFounded_lt.fix fun i v =>
    (extend_window (history (d i) (fun j => v j.val j.property)) (g i)).choose
  let H (i : Index) := history (d i) (fun j => f j.val)
  let B (i : Index) := A ∪ f '' Iio i
  have eq (i : Index) : range (H i) = B i := history_range (hd i) f
  have spec (i : Index) : Window (H i) (g i) ⊆ f i ∧
      (R0.AlmostDisjoint (B i) → ADFamily (insert (f i) (B i))) := by
    have e : f i = (extend_window (H i) (g i)).choose := WellFounded.fix_eq _ _ _
    have hi := (extend_window (H i) (g i)).choose_spec
    rw [← e,eq] at hi
    exact hi
  have step (i : Index) : ADFamily (insert (f i) (B i)) := by
    refine wellFounded_lt.induction (C := fun j => ADFamily (insert (f j) (B j))) i ?_
    intro j ih
    exact (spec j).2 ⟨ha.1.mono subset_union_left,
      ad_past f ha.2 (Iio j) (fun k hk => ih k hk)⟩
  let D := A ∪ f '' univ
  have ad : R0.AlmostDisjoint D :=
    ⟨ha.1.mono subset_union_left,ad_past f ha.2 univ fun j _ => step j⟩
  have size : #D ≤ ℵ₁ := by
    have left : #A ≤ ℵ₁ := (le_aleph0_iff_set_countable.mpr hc).trans aleph0_lt_aleph_one.le
    have right : #(f '' univ) ≤ ℵ₁ := by
      rw [image_univ]
      exact mk_range_le.trans_eq (mk_ord_toType _)
    exact (mk_union_le _ _).trans ((add_le_add left right).trans_eq
      (Cardinal.add_eq_right aleph0_lt_aleph_one.le le_rfl))
  refine ⟨D,subset_union_left,ad,size,fun X => ?_⟩
  obtain ⟨i,hit⟩ := hg f X
  refine ⟨H i,g i,?_,hit,_,Or.inr (mem_image_of_mem f (mem_univ i)),(spec i).1⟩
  rw [eq]
  exact union_subset_union Subset.rfl (image_mono (subset_univ _))

theorem Prepared.often (hp : Prepared Often D) : AlmostStronglySeparable D := by
  intro F hf
  have pos : FinPositive (generatedIdeal D) F := hf
  have good : UniversalGamma (generatedIdeal D) (fun _ => F) :=
    ⟨fun _ s m => (pos.1 s m).1,fun b hb =>
      finite_empty.subset fun _ bad => (bad (pos.2 b hb)).elim⟩
  obtain ⟨X,e⟩ := blockRows_of_gamma good
  obtain ⟨u,g,sub,hit,b,m,l⟩ := hp X
  refine ⟨b,m,(pack_often sub (fun n => congrFun e n) pos hit).mono ?_⟩
  exact fun _ k => ⟨k.1,k.2.trans l⟩

theorem Prepared.eventually (hp : Prepared Eventually D) : Raving (generatedIdeal D) := by
  intro X hx
  obtain ⟨Y,rfl⟩ := blockRows_of_gamma hx
  obtain ⟨u,g,sub,hit,b,m,l⟩ := hp Y
  refine ⟨b,inIdeal_of_mem m,(pack_eventually sub hx hit).subset ?_⟩
  rintro n bad ⟨s,hs,sm⟩
  exact bad ⟨s,hs,sm.trans l⟩

theorem exact_size (hd : MAD D) (le : #D ≤ ℵ₁) : #D = ℵ₁ :=
  le_antisymm le ((aleph_one_le_iff.mpr aleph0_lt_boundingNumber).trans
    (boundingNumber_le_almostDisjointnessNumber.trans (mad_card_lower hd)))

end InfinitaryCombinatorics.MADTheory.Parametrized
