import InfinitaryCombinatorics.Forcing.PartitionMADPromise

/-!
# Local ultrafilter restrictions of a Canjar extension

BGHR, arXiv:2206.14936, Theorem 81(1). For each forced positive X
there is densely a positive Y contained in X whose restricted ideal
is maximal. The disjunction deciding the side of a cut is Boolean;
it need not be decided by one condition for every cut at once.
-/

namespace InfinitaryCombinatorics.Forcing.PartitionMAD
open Set
variable {p q : Condition} {J : IdealTable} {X Y : Set ℕ}

def Atom (J : IdealTable) (p : Condition) (Y : Set ℕ) : Prop :=
  Pos J p Y ∧ ∀ b : Set ℕ, cone p ≤ J (Y ∩ b) ⊔ J (Y \ b)

/-- Failure of the Boolean disjunction yields one extension where both
sides are simultaneously positive. -/
theorem split_of_no_atom (hy : Pos J p Y) (bad : ¬ Atom J p Y) :
    ∃ q ≤ p, ∃ b : Set ℕ, Pos J q (Y ∩ b) ∧ Pos J q (Y \ b) := by
  by_contra absent
  refine bad ⟨hy,fun b => cone_le_of_dense (fun s sp => ?_)⟩
  obtain ⟨t,ts,l | l⟩ := decide_at s (J (Y ∩ b))
  · exact ⟨t,ts,l.trans le_sup_left⟩
  obtain ⟨u,ut,r | r⟩ := decide_at t (J (Y \ b))
  · exact ⟨u,ut.trans ts,r.trans le_sup_right⟩
  exact (absent ⟨u,(ut.trans ts).trans sp,b,(cone_mono ut).trans l,r⟩).elim

/-- Theorem 81(1), without assuming the ideal to come from the ground
model. The extension r and the positive trace Y are chosen together. -/
theorem CanjarAt.atom (hc : CanjarAt J p) (h : Valid J p) (hq : q ≤ p) (hx : Pos J q X) :
    ∃ r ≤ q, ∃ Y ⊆ X, Y.Infinite ∧ Atom J r Y := by
  by_contra bad
  let V := {v : Condition × Set ℕ // v.1 ≤ q ∧ v.2 ⊆ X ∧ Pos J v.1 v.2}
  have step (v : V) : ∃ w : V, ∃ t : Set ℕ, w.val.1 ≤ v.val.1 ∧ w.val.2 ⊆ v.val.2 ∧
      t ⊆ v.val.2 ∧ Pos J w.val.1 t ∧ Disjoint t w.val.2 := by
    obtain ⟨r,rv,b,hb,hb'⟩ := split_of_no_atom v.property.2.2
      (fun a => bad ⟨_,v.property.1,_,v.property.2.1,
        h.infinite (v.property.1.trans hq) v.property.2.2,a⟩)
    exact ⟨⟨(r,v.val.2 \ b),rv.trans v.property.1,diff_subset.trans v.property.2.1,hb'⟩,
      v.val.2 ∩ b,rv,diff_subset,inter_subset_left,hb,
      disjoint_left.mpr fun _ u v' => v'.2 u.2⟩
  choose r t down sub sub' pos hd using step
  let v (n : ℕ) : V := Nat.rec ⟨(q,X),le_rfl,Subset.rfl,hx⟩ (fun _ y => r y) n
  have ant : Antitone (fun n => (v n).val.1) := antitone_nat_of_succ_le fun n => down (v n)
  have mono : Antitone (fun n => (v n).val.2) := antitone_nat_of_succ_le fun n => sub (v n)
  have d (i j : ℕ) (lt : i < j) : Disjoint (t (v i)) (t (v j)) :=
    (hd (v i)).mono_right ((sub' (v j)).trans (mono (show i+1 ≤ j from lt)))
  obtain ⟨s,hs⟩ := countablyClosed _ ant
  refine hc.no_rows (X := fun n => t (v n)) h ((hs 0).trans hq)
    (fun i => (pos (v i)).mono (hs (i+1))) ?_
  intro i j ne
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact d i j lt
  exact (d j i lt).symm

end InfinitaryCombinatorics.Forcing.PartitionMAD

namespace InfinitaryCombinatorics.SetIdeal
open Set
variable {X : Set ℕ}

/-- Flatten a finite choice from the family of singleton tails. -/
theorem finite_singleton_rows {H : ℕ → Set (Set ℕ)}
    (sel : ∀ i, (H i).Finite ∧ H i ⊆ (fun n : ℕ => ({n} : Set ℕ)) '' (X \ Iic i)) :
    ∀ i, (⋃₀ H i).Finite ∧ ⋃₀ H i ⊆ X \ Iic i := by
  intro i
  constructor
  · apply (sel i).1.sUnion
    intro s hs
    obtain ⟨n,_,rfl⟩ := (sel i).2 hs
    exact finite_singleton n
  rintro a ⟨s,hs,ha⟩
  obtain ⟨n,hn,rfl⟩ := (sel i).2 hs
  exact (mem_singleton_iff.mp ha).symm ▸ hn

/-- For any injection into the row indices, unions over disjoint infinite
sets of those indices give disjoint positive sets. -/
theorem rows_of_positive_tails (P : Set ℕ → Prop) (F : ℕ → Set ℕ)
    (hf : ∀ n, (F n).Finite ∧ F n ⊆ X \ Iic n)
    (hp : ∀ D : Set ℕ, D.Infinite → P (⋃ n ∈ D, F n)) :
    ∃ Y : ℕ → Set ℕ, (∀ i, Y i ⊆ X ∧ P (Y i)) ∧ Pairwise (fun i j => Disjoint (Y i) (Y j)) := by
  choose b hb using fun n => (hf n).1.bddAbove
  let u (n : ℕ) : ℕ := Nat.rec 0 (fun _ k => max (k+1) (b k)) n
  have us : StrictMono u := strictMono_nat_of_lt_succ fun i =>
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have sep (i j) (lt : i < j) : Disjoint (F (u i)) (F (u j)) := by
    refine disjoint_left.mpr fun _ h₁ h₂ => (hf _).2 h₂ |>.2 ?_
    exact (hb _ h₁).trans ((show b (u i) ≤ u (i+1) from le_max_right _ _).trans
      (us.monotone lt))
  let Z (i : ℕ) := range (fun j => u (Nat.pair i j))
  have zi (i : ℕ) : (Z i).Infinite := infinite_range_of_injective
    (fun _ _ e => (Nat.pair_eq_pair.mp (us.injective e)).2)
  refine ⟨fun i => ⋃ n ∈ Z i, F n,fun i => ⟨?_,hp _ (zi i)⟩,?_⟩
  · intro a ha
    obtain ⟨n,_,he⟩ := mem_iUnion₂.mp ha
    exact ((hf n).2 he).1
  intro i j ne
  refine disjoint_left.mpr fun a ha ha' => ?_
  obtain ⟨_,⟨p,rfl⟩,h₁⟩ := mem_iUnion₂.mp ha
  obtain ⟨_,⟨q,rfl⟩,h₂⟩ := mem_iUnion₂.mp ha'
  rcases lt_trichotomy (Nat.pair i p) (Nat.pair j q) with lt | e | lt
  · exact disjoint_left.mp (sep _ _ lt) h₁ h₂
  · exact ne (Nat.pair_eq_pair.mp e).1
  exact disjoint_left.mp (sep _ _ lt) h₂ h₁

end InfinitaryCombinatorics.SetIdeal

/-!
# No Hurewicz extension of the generic MAD

BGHR, arXiv:2206.14936, Theorem 81(3). A direct proof using finite
selections instead of an iterated forcing claim. Both the positive rows
and their finite witnesses are found below the same stronger condition.
-/

namespace InfinitaryCombinatorics.Forcing.PartitionMAD
open Set
variable {p q : Condition} {J : IdealTable} {X : Set ℕ}

theorem HurewiczAt.rows (hu : HurewiczAt J p) (h : Valid J p)
    (hq : q ≤ p) (hx : Pos J q X) :
    ∃ r ≤ q, ∃ Y : ℕ → Set ℕ, (∀ i, Y i ⊆ X ∧ Pos J r (Y i)) ∧
      Pairwise (fun i j => Disjoint (Y i) (Y j)) := by
  have ht (n : ℕ) : Pos J q (X \ Iic n) :=
    h.minus hq hx ((cone_mono hq).trans (h.finite _ (finite_le_nat n)))
  obtain ⟨r,rq,H,sel,hD⟩ := hu q hq _ (fun n => (ht n).singletons h hq)
  exact ⟨r,rq,SetIdeal.rows_of_positive_tails (Pos J r) _ (SetIdeal.finite_singleton_rows sel)
    (fun D inf => (hD D inf).flatten)⟩

theorem not_hurewicz (h : Valid J p) : ¬ HurewiczAt J p := by
  intro hu
  obtain ⟨r,rp,Y,hy,dis⟩ := hu.rows h le_rfl h.proper
  exact hu.canjar.no_rows h rp (fun i => (hy i).2) dis

/-- The generic witness and the exclusion use the very same cone. -/
theorem generic_no_hurewicz (hi : p.family.Infinite) :
    GenericMADBelow p ∧ ∀ q ≤ p, ∀ J, Valid J q → ¬ HurewiczAt J q :=
  ⟨generic_mad hi,fun _ _ _ h => not_hurewicz h⟩

end InfinitaryCombinatorics.Forcing.PartitionMAD
