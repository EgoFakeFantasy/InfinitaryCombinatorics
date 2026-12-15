import InfinitaryCombinatorics.MAD.AnalyticPositiveTrees

/-!
# The category lower bound for analytic ideals

Chodounský–Guzmán–Hrušák, arXiv:1501.02400, Corollary 23.
Use independently coded rows in Cantor space to select a single block
from each demand. Avoiding any particular ideal member is open dense;
one needs only as many demands as the size of the ideal basis.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set Cardinal MeasureTheory Invariants Invariants.Cichon

variable {J : SetIdeal ℕ}

theorem finSelective_of_small_basis {E : Set (Set ℕ)} (hb : J.Basis E)
    (lt : #E < covering category) : J.FinSelective := by
  classical
  intro X hx
  have cnt (n : ℕ) : (X n).Countable := by
    apply (Set.countable_range fun s : Finset ℕ => (s : Set ℕ)).mono
    intro t m
    have h : t.Finite := ((hx n).1 t m).1
    exact ⟨h.toFinset,h.coe_toFinset⟩
  have ex (n : ℕ) : (X n).Nonempty := by
    obtain ⟨t,m,_⟩ := (hx n).2 _ J.empty_small
    exact ⟨t,m⟩
  choose u hu using fun n => (cnt n).exists_eq_range (ex n)
  let mark (n k : ℕ) : Set Real₂ :=
    {x | x (Nat.pair n k) = true} ∩
      ⋂ i ∈ Finset.range k, {x | x (Nat.pair n i) = false}
  have op (n k : ℕ) : IsOpen (mark n k) := by
    have bit (i : ℕ) (a : Bool) : IsOpen {x : Real₂ | x i = a} :=
      (isOpen_discrete ({a} : Set Bool)).preimage
        (show Continuous (fun x : Real₂ => x i) from continuous_apply i)
    refine (bit (Nat.pair n k) true).inter ?_
    exact isOpen_biInter_finset fun i _ => bit (Nat.pair n i) false
  have det {x : Real₂} {n i j : ℕ} (a : x ∈ mark n i) (b : x ∈ mark n j) : i = j := by
    rcases lt_trichotomy i j with l|e|l
    · exact absurd ((show x (Nat.pair n i) = true from a.1).symm.trans
        (mem_iInter₂.mp b.2 i (Finset.mem_range.mpr l))) (by decide)
    · exact e
    exact absurd ((show x (Nat.pair n j) = true from b.1).symm.trans
      (mem_iInter₂.mp a.2 j (Finset.mem_range.mpr l))) (by decide)
  let D (b : E) := ⋃ n, ⋃ k : {k // Disjoint (u n k) b.val}, mark n k.val
  have small (b : E) : category.Small (· ∈ D b)ᶜ := by
    have o : IsOpen (D b) := isOpen_iUnion fun _ => isOpen_iUnion fun _ => op _ _
    have d : Dense (D b) := by
      apply dense_iff_inter_open.mpr
      rintro S hS ⟨y,hy⟩
      obtain ⟨n,sub⟩ := cylinder_inside hS hy
      obtain ⟨a,m,h⟩ := (hx n).2 b.val (hb.1 _ b.property)
      obtain ⟨k,rfl⟩ := show a ∈ range (u n) from hu n ▸ m
      let x (j : ℕ) := if j < n then y j else decide (j = Nat.pair n k)
      refine ⟨x,sub (fun _ h' => if_pos h'),mem_iUnion.mpr ⟨n,
        mem_iUnion.mpr ⟨⟨k,h⟩,?_,?_⟩⟩⟩
      · change x (Nat.pair n k) = true
        simp [x,(Nat.left_le_pair n k).not_gt]
      apply mem_iInter₂.mpr
      intro i hi
      change x (Nat.pair n i) = false
      have ne : Nat.pair n i ≠ Nat.pair n k :=
        fun e => (Finset.mem_range.mp hi).ne (Nat.pair_eq_pair.mp e).2
      simp [x,(Nat.left_le_pair n i).not_gt,ne]
    apply IsNowhereDense.isMeagre
    change IsNowhereDense ((D b)ᶜ : Set Real₂)
    exact (isClosed_isNowhereDense_iff_compl.mpr (by rw [compl_compl]; exact ⟨o,d⟩)).2
  have ex' : ∃ x, ∀ b : E, x ∈ D b := by
    by_contra! no
    have cov : category.Cover (range fun b : E => (D b)ᶜ) := by
      constructor
      · rintro _ ⟨b,rfl⟩
        exact small b
      apply eq_univ_of_forall
      intro x
      obtain ⟨b,miss⟩ := no x
      exact ⟨_,mem_range_self b,miss⟩
    exact lt.not_ge ((minimumSize_le cov).trans mk_range_le)
  obtain ⟨x,hx'⟩ := ex'
  have decode (n : ℕ) : ∃ r, ∀ k, x ∈ mark n k → r = k := by
    by_cases h : ∃ k, x ∈ mark n k
    · obtain ⟨k,m⟩ := h
      exact ⟨k,fun _ q => det m q⟩
    exact ⟨0,fun k q => (h ⟨k,q⟩).elim⟩
  choose r hr using decode
  have sel (n) : u n (r n) ∈ X n := by rw [hu n]; exact mem_range_self _
  refine ⟨fun n => u n (r n),sel,?_,?_⟩
  · rintro _ ⟨n,rfl⟩
    exact (hx _).1 _ (sel n)
  intro a ha
  obtain ⟨b,m,sub⟩ := hb.2 a ha
  obtain ⟨n,t⟩ := mem_iUnion.mp (hx' ⟨b,m⟩)
  obtain ⟨k,z⟩ := mem_iUnion.mp t
  refine ⟨_,mem_range_self n,?_⟩
  change Disjoint (u n (r n)) a
  rw [hr n _ z]
  exact k.property.mono_right sub

theorem analytic_cov_le_cof (hj : J.Admissible) (an : AnalyticSet J.codes)
    (big : ¬ J.dual.IsCountablyGenerated) : covering category ≤ cofinality J := by
  by_contra! small
  obtain ⟨E,hb,e⟩ := minimum_basis J
  exact big ((analytic_finSelective_iff hj an).mp
    (finSelective_of_small_basis hb (e.trans_lt small)))

theorem borel_cov_le_cof (hj : J.Admissible) (b : MeasurableSet J.codes)
    (big : ¬ J.dual.IsCountablyGenerated) : covering category ≤ cofinality J := by
  letI : MetricSpace (ℕ → Bool) := TopologicalSpace.metrizableSpaceMetric (ℕ → Bool)
  haveI : CompleteSpace (ℕ → Bool) := completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete
  haveI : PolishSpace (ℕ → Bool) := by constructor
  exact analytic_cov_le_cof hj b.analyticSet big

end InfinitaryCombinatorics.SetIdeal
