import InfinitaryCombinatorics.MAD.BlockSplitting
import InfinitaryCombinatorics.Invariants.PseudoIntersection
import InfinitaryCombinatorics.MAD.Spectrum

/-! Weak separation uses infinite intersection on the positive side and
finite intersection on the other side. We prove both bounds on ap directly:
finite approximations give the lower bound, paths through the binary tree
give the upper bound. In particular, no inequality is needed as a hypothesis. -/
namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants Invariants.Cichon
open TBE.MADSlicing

variable {A : Set (Set ℕ)}

/-- Finite approximations to a separator. The dummy natural number in a
code gives infinitely many realizations even when the positive side is empty. -/
theorem weaklySeparable_of_lt_p (ha : ADFamily A) (hc : #A < pseudoIntersectionNumber) :
    WeaklySeparable A := by
  classical
  intro B _
  let e : ℕ ≃ ℕ × Finset ℕ := Classical.choice inferInstance
  let trial (k : ℕ) : Set ℕ := ↑(e k).2
  let test (i : A × ℕ) := {k : ℕ |
    (i.1.val ∈ B → ∃ n ∈ trial k, n ∈ i.1.val ∧ i.2 ≤ n) ∧
    (i.1.val ∉ B → ∀ n ∈ trial k, n ∉ i.1.val)}
  have cen : R0.Centered (range test) := by
    intro F hF hf _
    have cov : ∃ J : Set (A × ℕ), J.Finite ∧ F ⊆ test '' J := by
      choose g hg using fun v : F => (show ∃ x, test x = v.val from hF v.property)
      letI := hf.fintype
      exact ⟨range g,finite_range _,fun v hv => ⟨_,mem_range_self ⟨v,hv⟩,hg ⟨v,hv⟩⟩⟩
    obtain ⟨J,hj,hsub⟩ := cov
    let D := (fun i : A × ℕ => i.1.val) '' {i ∈ J | i.1.val ∉ B}
    have hD : D.Finite := (hj.sep _).image _
    have dA : D ⊆ A := by rintro _ ⟨i,_,rfl⟩; exact i.1.property
    let E := {i ∈ J | i.1.val ∈ B}
    have pos (i : E) : ∃ m ∈ i.val.1.val \ ⋃₀ D, i.val.2 ≤ m := by
      have hn : i.val.1.val ∉ D := by
        rintro ⟨j,⟨_,h⟩,he⟩
        change j.1.val = i.val.1.val at he
        exact h (he.symm ▸ i.property.2)
      apply infinite_tail_point
      intro h
      apply ha.1 _ i.val.1.property
      apply (h.union (finite_inter_sUnion (TBE.ad_iff.mpr ha) hD dA i.val.1.property hn)).subset
      intro n hh
      by_cases hn' : n ∈ ⋃₀ D
      · exact Or.inr ⟨hh,hn'⟩
      · exact Or.inl ⟨hh,hn'⟩
    choose g hg hg' using pos
    letI := (show E.Finite from hj.sep _).fintype
    let V := (finite_range g).toFinset
    refine infinite_of_injective_forall_mem (f := fun r : ℕ => e.symm (r,V))
      (fun _ _ h => congrArg Prod.fst (e.symm.injective h)) ?_
    intro r
    apply mem_iInter₂.mpr
    intro v hv
    obtain ⟨j,hj',rfl⟩ := hsub hv
    have eq : trial (e.symm (r,V)) = range g := by ext; simp [trial,V]
    constructor
    · intro h
      rw [eq]
      let i : E := ⟨j,hj',h⟩
      exact ⟨_,mem_range_self i,(hg i).1,hg' i⟩
    · intro h
      rw [eq]
      rintro _ ⟨i,rfl⟩ hs
      exact (hg i).2 (mem_sUnion.mpr ⟨_,⟨j,⟨hj',h⟩,rfl⟩,hs⟩)
  have size : #(range test) < pseudoIntersectionNumber := by
    apply mk_range_le.trans_lt
    simp only [mk_prod,mk_nat,lift_id]
    exact mul_lt_of_lt (aleph0_lt_aleph_one.trans_le pseudo_bounds.1).le hc
      (aleph0_lt_aleph_one.trans_le pseudo_bounds.1)
  have ps : ∃ p, PseudoIntersection (range test) p :=
    by_contradiction fun h => size.not_ge (minimumSize_le (P := PseudoWitness) ⟨cen,h⟩)
  obtain ⟨p,hi,hp⟩ := ps
  refine ⟨⋃ k ∈ p, trial k, fun a h => ?_⟩
  constructor
  · intro hin
    by_contra hn
    let i : A × ℕ := (⟨a,h⟩,0)
    apply hin
    apply ((hp _ (mem_range_self i)).biUnion (t := trial)
      (fun k _ => Finset.finite_toSet _)).subset
    rintro n ⟨hna,ht⟩
    obtain ⟨k,hk,hkn⟩ := mem_iUnion₂.mp ht
    exact mem_iUnion₂.mpr ⟨k,⟨hk,fun e' => e'.2 hn n hkn hna⟩,hkn⟩
  · intro hm hf
    obtain ⟨N,hN⟩ := hf.bddAbove
    let i : A × ℕ := (⟨a,h⟩,N+1)
    have ex : ∃ k ∈ p, k ∈ test i := by
      by_contra! hne
      exact hi ((hp _ (mem_range_self i)).subset (fun k hk => ⟨hk,hne k hk⟩))
    obtain ⟨k,hk,hki⟩ := ex
    obtain ⟨n,ht,hna,hl⟩ := hki.1 hm
    exact (Nat.not_succ_le_self N) (hl.trans (hN ⟨hna,mem_iUnion₂.mpr ⟨k,hk,ht⟩⟩))

/-- The old finite supports and infinite paths given by an unbounded family
cannot be weakly separated. A cofinal supply of long gaps suffices. -/
theorem nonseparable_of_unbounded {U : Set (ℕ → ℕ)}
    (hu : ¬ ∃ g, ∀ f ∈ U, EventuallyLE f g) :
    ∃ A, ADFamily A ∧ ¬ WeaklySeparable A ∧ #A ≤ #U := by
  classical
  let e : ℕ × Finset ℕ ≃ ℕ := Classical.choice inferInstance
  let node (s : Set ℕ) (n : ℕ) := e (n,((finite_le_nat n).inter_of_right s).toFinset)
  have node_inj (s) : Function.Injective (node s) :=
    fun _ _ h => congrArg Prod.fst (e.injective h)
  have agree {s t : Set ℕ} {n m : ℕ} (h : node s n = node t m) :
      n = m ∧ ∀ i ≤ n, i ∈ s ↔ i ∈ t := by
    have eq : n = m := congrArg Prod.fst (e.injective h)
    subst m
    have eq' := congrArg Prod.snd (e.injective h)
    exact ⟨rfl,fun i hi => by simpa [hi] using
      (show i ∈ ((finite_le_nat n).inter_of_right s).toFinset ↔
        i ∈ ((finite_le_nat n).inter_of_right t).toFinset from
        (congrArg (fun S : Finset ℕ => i ∈ S) eq').to_iff)⟩
  let path (s : Set ℕ) := range (node s)
  have had : ADFamily (range path) := by
    constructor
    · rintro _ ⟨s,rfl⟩
      exact infinite_range_of_injective (node_inj s)
    · rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ ne
      obtain ⟨i,hi⟩ : ∃ i, ¬ (i ∈ s ↔ i ∈ t) :=
        by_contradiction fun h => ne (congrArg path (Set.ext fun i =>
          by_contradiction fun hn => h ⟨i,hn⟩))
      apply ((finite_lt_nat i).image (node s)).subset
      rintro _ ⟨⟨n,rfl⟩,⟨m,h⟩⟩
      exact ⟨n,lt_of_not_ge fun hn => hi ((agree h.symm).2 _ hn),rfl⟩
  let D := range fun s : Finset ℕ => path ↑s
  let X (f : ℕ → ℕ) := range (stop f 0)
  let B := (path ∘ X) '' U
  have hb : #U ≥ boundingNumber := csInf_le' ⟨U,hu,rfl⟩
  refine ⟨D ∪ B,had.mono (union_subset (by rintro _ ⟨s,rfl⟩; exact mem_range_self _)
    (by rintro _ ⟨f,_,rfl⟩; exact mem_range_self _)),?_,?_⟩
  · intro hsep
    obtain ⟨T,hT⟩ := hsep D subset_union_left
    have cut (r : ℕ) (s : Finset ℕ) : ∃ n > r, node ↑s n ∈ T := by
      have hi := (hT (path ↑s) (Or.inl (mem_range_self s))).2 (mem_range_self s)
      by_contra! hn
      apply hi
      apply ((finite_le_nat r).image (node ↑s)).subset
      rintro _ ⟨⟨n,rfl⟩,ht⟩
      exact ⟨n,le_of_not_gt (fun h' => hn n h' ht),rfl⟩
    choose w hw hwt using cut
    let g (r) := (Finset.range (r+1)).powerset.sup (w r)
    obtain ⟨f,hf,hn⟩ : ∃ f ∈ U, ¬ EventuallyLE f (fun n => stop g 0 (2*n+1)) :=
      by_contradiction fun h => hu ⟨_,fun f hf => by_contradiction fun hh => h ⟨f,hf,hh⟩⟩
    have hi : (path (X f) ∩ T).Infinite := by
      intro hfin
      obtain ⟨N,hN⟩ := (hfin.preimage (node_inj (X f)).injOn).bddAbove
      obtain ⟨k,hk,hk'⟩ := (wide_blocks hn).exists_gt N
      let r := stop f 0 k
      let s := ((finite_le_nat r).inter_of_right (X f)).toFinset
      let n := w r s
      have lo : r < n := hw _ _
      have up : n < stop f 0 (k+1) := by
        apply lt_of_le_of_lt _ hk
        apply Finset.le_sup (f := w r)
        exact Finset.mem_powerset.mpr (fun i he => Finset.mem_range.mpr
          (Nat.lt_succ_of_le ((Finite.mem_toFinset _).mp he).2))
      have eq : node (X f) n = node (↑s) n := by
        apply congrArg e
        apply Prod.ext
        · rfl
        change ((finite_le_nat n).inter_of_right (X f)).toFinset =
          ((finite_le_nat n).inter_of_right (s : Set ℕ)).toFinset
        ext i
        simp only [Finite.mem_toFinset,mem_inter_iff,mem_setOf_eq,Finset.mem_coe,s]
        exact ⟨fun ⟨hi,he⟩ => ⟨⟨hi,by
          obtain ⟨j,rfl⟩ := hi
          exact (stop_lt f 0).monotone (Nat.le_of_lt_succ
            ((stop_lt f 0).lt_iff_lt.mp (he.trans_lt up)))⟩,he⟩,fun h => ⟨h.1.1,h.2⟩⟩
      have ht : node (X f) n ∈ T := eq.symm ▸ hwt r s
      exact (hk'.trans_le ((stop_lt f 0).id_le k) |>.trans lo).not_ge
        (hN (show n ∈ node (X f) ⁻¹' (path (X f) ∩ T) from ⟨mem_range_self _,ht⟩))
    obtain ⟨s,hs⟩ := (hT (path (X f)) (Or.inr (mem_image_of_mem (path ∘ X) hf))).1 hi
    change path ↑s = path (X f) at hs
    have ex : X f ⊆ (s : Set ℕ) := by
      intro i h
      obtain ⟨m,hm⟩ := (show node (X f) i ∈ path ↑s by rw [hs]; exact mem_range_self _)
      exact ((agree hm.symm).2 i le_rfl).mp h
    exact infinite_range_of_injective (stop_lt f 0).injective (s.finite_toSet.subset ex)
  · refine (mk_union_le _ _).trans ?_
    have le : #D ≤ ℵ₀ := mk_range_le.trans_eq (by rw [mk_finset_of_infinite,mk_nat])
    exact (add_le_add le (mk_image_le (f := path ∘ X) (s := U))).trans_eq
      (add_eq_right (aleph0_lt_boundingNumber.le.trans hb) (aleph0_lt_boundingNumber.le.trans hb))

/-- In particular the defining minimum of ap is nonempty and attained. -/
theorem separation_attained :
    ∃ A, ADFamily A ∧ ¬ WeaklySeparable A ∧ #A = almostDisjointSeparationNumber := by
  obtain ⟨_,U,hU,_⟩ := unboundedCardinals_nonempty
  obtain ⟨A,hA,hn,_⟩ := nonseparable_of_unbounded hU
  exact csInf_mem (show nonseparableCardinals.Nonempty from ⟨_,A,hA,hn,rfl⟩)

/-- The two comparisons are independent of any additional cardinal hypotheses. -/
theorem separation_bounds : pseudoIntersectionNumber ≤ almostDisjointSeparationNumber ∧
    almostDisjointSeparationNumber ≤ boundingNumber := by
  constructor
  · obtain ⟨A,ha,hn,he⟩ := separation_attained
    rw [← he]
    exact le_of_not_gt fun h => hn (weaklySeparable_of_lt_p ha h)
  · obtain ⟨U,hU,he⟩ := (show boundingNumber ∈ unboundedCardinals from
      csInf_mem unboundedCardinals_nonempty)
    obtain ⟨A,ha,hn,h⟩ := nonseparable_of_unbounded hU
    exact (show almostDisjointSeparationNumber ≤ #A from
      csInf_le' ⟨A,ha,hn,rfl⟩).trans (h.trans_eq he)

end InfinitaryCombinatorics.MADTheory
