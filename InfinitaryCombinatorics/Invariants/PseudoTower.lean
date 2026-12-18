import InfinitaryCombinatorics.Invariants.TowerInterpolation

/-!
# The pseudointersection number equals the tower number

Use the existing 𝔭 ≤ 𝔱. For the other direction suppose 𝔭 < 𝔱 and
select through the finite traces of a centered family of size 𝔭.
Interpolation uses finite tables, common infinite supports and a
colouring of pairs. The proof needs neither an ultrafilter with
extra properties nor a cardinal arithmetic hypothesis.

References:
* Malliaris and Shelah, *Cofinality spectrum theorems in model theory,
  set theory and general topology*, https://arxiv.org/abs/1208.5424.
* Ulrich, *A streamlined proof of 𝔭 = 𝔱*, §§2–4,
  https://arxiv.org/abs/1810.09426. The finite argument here uses
  paired upper bounds in place of the internal tree in Lemma 3.6.
-/

namespace InfinitaryCombinatorics.Invariants
open Set Filter Cardinal

namespace FiniteSelection

/-- Select from finite sets on an infinite support at the putative
first failure of centered selection. -/
theorem select_at_p {X : ℕ → Type} [∀ n, Finite (X n)] [∀ n, Nonempty (X n)]
    (gap : pseudoIntersectionNumber < towerNumber)
    (P : pseudoIntersectionNumber.ord.ToType → ∀ n, X n → Prop)
    (ok : ∀ u : Finset pseudoIntersectionNumber.ord.ToType,
      ∀ᶠ n in atTop, ∃ x, ∀ i ∈ u, P i n x) :
    ∃ t : Set ℕ, t.Infinite ∧ ∃ x : ∀ n, X n, ∀ i, ∀ᶠ n in along t, P i n (x n) := by
  have inf := (aleph_one_le_iff.mp pseudo_bounds.1).le
  have card := mk_ord_toType pseudoIntersectionNumber
  have : Nonempty pseudoIntersectionNumber.ord.ToType :=
    mk_ne_zero_iff.mp ((aleph0_pos.trans_le inf).trans_eq card.symm).ne'
  have sm (i : pseudoIntersectionNumber.ord.ToType) : #(Iio i) < pseudoIntersectionNumber :=
    (mk_Iio_lt i (by rw [mk_ord_toType,Ordinal.type_toType])).trans_eq card
  obtain ⟨t,ht,_,rest⟩ := select_of_interpolation (card.trans_lt gap) sm infinite_univ P
    (fun u => (ok u).filter_mono inf_le_left)
    (fun _ h => interpolate inf gap le_rfl h)
  exact ⟨t,ht,rest⟩

/-- A finite list of requirements asks for one common member above
finitely many lower bounds. The finite search space at n is [0,n]. -/
theorem centered_requirements {I : Type} {A : Set (Set ℕ)} (hc : R0.Centered A)
    (e : I → A × ℕ) (u : Finset I) :
    ∀ᶠ n in atTop, ∃ x : Fin (n+1), ∀ i ∈ u,
      x.val ∈ (e i).1.val ∧ (e i).2 < x.val := by
  let F := (fun i => (e i).1.val) '' (u : Set I)
  have big : (⋂ a ∈ F, a).Infinite := by
    by_cases h : F.Nonempty
    · exact hc F (by rintro _ ⟨i,_,rfl⟩; exact (e i).1.property) (u.finite_toSet.image _) h
    simpa [Set.not_nonempty_iff_eq_empty.mp h] using (infinite_univ : (univ : Set ℕ).Infinite)
  obtain ⟨k,hk⟩ := (u.finite_toSet.image (fun i => (e i).2)).bddAbove
  obtain ⟨x,hx,lt⟩ := infinite_exists_gt big k
  apply (eventually_ge_atTop x).mono
  intro n h
  refine ⟨⟨x,Nat.lt_succ_of_le h⟩,fun i hi => ?_⟩
  exact ⟨mem_iInter₂.mp hx _ ⟨i,hi,rfl⟩,(hk ⟨i,hi,rfl⟩).trans_lt lt⟩

theorem at_minimum {A : Set (Set ℕ)} (hc : R0.Centered A)
    (size : #A = pseudoIntersectionNumber) (gap : pseudoIntersectionNumber < towerNumber) :
    ∃ p, PseudoIntersection A p := by
  have inf := (aleph_one_le_iff.mp pseudo_bounds.1).le
  have card : #(A × ℕ) = pseudoIntersectionNumber := by
    rw [mk_prod,lift_id,lift_id,size,mk_nat,mul_eq_max inf le_rfl,max_eq_left inf]
  obtain ⟨e⟩ := Cardinal.eq.mp ((mk_ord_toType _).trans card.symm)
  obtain ⟨s,hs,x,ok⟩ := select_at_p (X := fun n => Fin (n+1)) gap
    (fun i _ y => y.val ∈ (e i).1.val ∧ (e i).2 < y.val)
    (centered_requirements hc e)
  let v (n) := (x n).val
  have hit (a : A) (k : ℕ) : ∀ᶠ n in along s, v n ∈ a.val ∧ k < v n := by
    obtain ⟨i,hi⟩ := e.surjective (a,k)
    have h := ok i
    rw [hi] at h
    exact h
  refine ⟨v '' s,?_,?_⟩
  · obtain ⟨a⟩ := mk_ne_zero_iff.mp (show #A ≠ 0 from
      ((aleph0_pos.trans_le inf).trans_eq size.symm).ne')
    have alive := live hs
    apply Set.infinite_of_forall_exists_gt
    intro k
    obtain ⟨n,hn,_,lt⟩ := (on_support.and (hit a k)).exists
    exact ⟨v n,mem_image_of_mem _ hn,lt⟩
  intro a ha
  apply ((along_iff.mp ((hit ⟨a,ha⟩ 0).mono fun _ h => h.1)).image v).subset
  rintro _ ⟨⟨n,hn,rfl⟩,miss⟩
  exact ⟨n,⟨hn,miss⟩,rfl⟩

end FiniteSelection

/-- Malliaris–Shelah, the reverse inequality. -/
theorem towerNumber_le_pseudoIntersectionNumber :
    towerNumber ≤ pseudoIntersectionNumber := by
  apply le_of_not_gt
  intro gap
  obtain ⟨_,hp,_⟩ := pseudo_of_splitting R0.splitting_univ
  obtain ⟨A,ha,size⟩ := minimumSize_attained ⟨_,hp⟩
  exact ha.2 (FiniteSelection.at_minimum ha.1 size gap)

/-- The pseudointersection and tower numbers coincide. -/
theorem pseudoIntersectionNumber_eq_towerNumber :
    pseudoIntersectionNumber = towerNumber :=
  le_antisymm tower_bounds.1 towerNumber_le_pseudoIntersectionNumber

end InfinitaryCombinatorics.Invariants
