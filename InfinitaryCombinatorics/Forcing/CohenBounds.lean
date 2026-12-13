import InfinitaryCombinatorics.Forcing.Counting
import InfinitaryCombinatorics.Forcing.BaireNames
import InfinitaryCombinatorics.Invariants.Bounding

/-! The Boolean values of 𝔟, 𝔡 and the size of Baire space for a product
of Cohen reals. Only the upper estimates for 𝔡 and the continuum use
the cardinal arithmetic hypothesis. -/

namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Cohen

variable {I : Type}

noncomputable def row (i : I) (n : ℕ) := value (i,n)

theorem row_name (i : I) : PartitionName (row i) :=
  ⟨fun n => total (i,n),fun n => exclusive (i,n)⟩

theorem off_support {J : Type} [Countable J] (w : J → Algebra I) :
    ∃ U : Set I, U.Countable ∧ ∀ i ∉ U, ∀ (j : J) (p : Poset (I × ℕ)),
      cone p ⊓ w j ≠ ⊥ → ∀ n, (i,n) ∉ support p → ∀ a, ∃ r ≤ p,
        cone r ≤ w j ∧ cone r ≤ row i n a := by
  obtain ⟨s,c,h⟩ := countable_support w
  exact ⟨_,c.image Prod.fst,fun _ hi j _ hp _ fresh =>
    (h j).fresh hp (fun mem => hi (mem_image_of_mem Prod.fst mem)) fresh⟩

theorem fresh_tail (p : Poset (I × ℕ)) (i : I) {s : Set ℕ}
    (hs : s.Infinite) (k : ℕ) : ∃ n ∈ s, k ≤ n ∧ (i,n) ∉ support p := by
  obtain ⟨n,⟨ns,out⟩,l⟩ := infinite_tail_point
    (hs.diff ((support p).finite_toSet.image Prod.snd)) k
  exact ⟨n,ns,l,fun h => out (mem_image_of_mem Prod.snd h)⟩

theorem few_bounded {v : ℕ → ℕ → Algebra I} (hv : PartitionName v) :
    {i | leStar (row i) v ≠ ⊥}.Countable := by
  obtain ⟨U,c,h⟩ := off_support (fun t : ℕ × ℕ => v t.1 t.2)
  apply c.mono
  intro i hi
  by_contra out
  apply hi
  refine iSup_eq_bot.mpr (fun k => cone_dense.detect ?_)
  rintro _ ⟨p,rfl⟩ l
  obtain ⟨n,_,kn,fresh⟩ := fresh_tail p i infinite_univ k
  obtain ⟨a,ha⟩ := hv.possible (cone_pos p) n
  obtain ⟨r,rp,a1,a2⟩ := h i out (n,a) p ha n fresh (a+1)
  have test : cone r ≤ relationValue (· ≤ ·) (row i n) (v n) :=
    (cone_mono rp).trans (l.trans ((iInf_le _ n).trans (iInf_le _ kn)))
  exact Nat.not_succ_le_self a (relationValue.decide (cone_pos r) a2 a1 test)

theorem outside {J : Type} (big : ℵ₁ ≤ #I) (small : #J < #I)
    (s : J → Set I) (cnt : ∀ j, (s j).Countable) : ∃ i, ∀ j, i ∉ s j := by
  have b := SmallUnions.uniform small (aleph0_lt_aleph_one.le.trans big) s
    (aleph0_lt_aleph_one.trans_le big) (fun j => le_aleph0_iff_set_countable.mpr (cnt j))
  by_contra! n
  have sub : (univ : Set I) ⊆ ⋃ j, s j := fun i _ => mem_iUnion.mpr (n i)
  exact b.not_ge ((mk_univ (α := I)).symm.le.trans (mk_le_mk_of_subset sub))

theorem one_outside (big : ℵ₁ ≤ #I) :
    ∃ S : Set I, #S ≤ ℵ₁ ∧ ∀ U : Set I, U.Countable → ∃ i ∈ S, i ∉ U := by
  obtain ⟨e⟩ := (show Nonempty ((ℵ₁ : Cardinal).ord.ToType ↪ I) from (mk_ord_toType _).le.trans big)
  have eq : #(range e) = ℵ₁ := by
    simpa only [lift_id,mk_ord_toType] using mk_range_eq_of_injective e.injective
  refine ⟨_,eq.le,fun U c => ?_⟩
  by_contra! n
  exact aleph0_lt_aleph_one.not_ge (eq.symm.le.trans
    (le_aleph0_iff_set_countable.mpr (c.mono n)))

theorem bounding (big : ℵ₁ ≤ #I) :
    BoundingValue PartitionName PartitionName (leStar (B := Algebra I)) ℵ₁ := by
  obtain ⟨S,size,miss⟩ := one_outside big
  refine ⟨⟨row '' S,mk_image_le.trans size,?_,?_⟩,fun _ small => small_bounded small⟩
  · rintro _ ⟨i,_,rfl⟩
    exact row_name i
  intro v hv
  obtain ⟨i,hi,out⟩ := miss _ (few_bounded hv)
  exact bot_unique ((iInf_le_of_le (row i) (iInf_le _ (mem_image_of_mem row hi))).trans_eq
    (Classical.byContradiction out))

theorem fresh_row (big : ℵ₁ ≤ #I) {J : Type} (small : #J < #I)
    (f : J → ℕ → ℕ → Algebra I) (h : ∀ j, PartitionName (f j)) :
    ∃ i, ∀ j, leStar (row i) (f j) = ⊥ := by
  obtain ⟨i,hi⟩ := outside big small _ (fun j => few_bounded (h j))
  exact ⟨i,fun j => Classical.byContradiction (hi j)⟩

theorem dominating (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I) :
    DominatingValue PartitionName PartitionName (leStar (B := Algebra I)) #I := by
  have bound := count_sequences (count_sequences
    (size (aleph0_lt_aleph_one.le.trans big) pow) pow) pow
  refine ⟨⟨{f | PartitionName f},(mk_set_le _).trans bound,fun _ h => h,fun v hv =>
    top_unique (le_iSup_of_le v (le_iSup_of_le hv (leStar_self hv).ge))⟩,?_⟩
  intro J small f h
  obtain ⟨i,hi⟩ := fresh_row big small f h
  exact ⟨_,row_name i,hi⟩

/-- Equality of two Baire names, tested coordinate by coordinate. -/
noncomputable def sameReal (v w : ℕ → ℕ → Algebra I) : Algebra I :=
  ⨅ n, relationValue (· = ·) (v n) (w n)

theorem distinct {i j : I} (ne : i ≠ j) : sameReal (row i) (row j) = ⊥ := by
  refine cone_dense.detect ?_
  rintro _ ⟨p,rfl⟩ l
  obtain ⟨n,hn,_,hi⟩ := fresh_tail p i
    (infinite_univ.diff ((support p).finite_toSet.image Prod.snd)) 0
  have hj : (j,n) ∉ support p := fun h => hn.2 (mem_image_of_mem Prod.snd h)
  classical
  let t : Poset (I × ℕ) := OrderDual.toDual ⟨{((i,n),0),((j,n),1)},by
    intro k a b ha hb
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at ha hb
    grind⟩
  have agree : Compatible p t := by
    apply compatible
    intro k a b ha hb
    change (k,b) ∈ ({((i,n),0),((j,n),1)} : Finset ((I × ℕ) × ℕ)) at hb
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hb
    rcases hb with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact (hi (mem_support.mpr ⟨_,ha⟩)).elim
    · exact (hj (mem_support.mpr ⟨_,ha⟩)).elim
  obtain ⟨r,rp,rt⟩ := agree
  have ha : ((i,n),0) ∈ graph t := Finset.mem_insert_self _ _
  have hb : ((j,n),1) ∈ graph t := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  exact Nat.zero_ne_one (relationValue.decide (cone_pos r)
    ((cone_mono rt).trans (decides ha)) ((cone_mono rt).trans (decides hb))
    ((cone_mono rp).trans (l.trans (iInf_le _ n))))

/-- A family of pairwise forced distinct reals and a matching
bound on the entire set of Baire names. -/
theorem continuum (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I) :
    (∀ i j : I, i ≠ j → sameReal (row i) (row j) = ⊥) ∧
    #{v : ℕ → ℕ → Algebra I | PartitionName v} ≤ #I :=
  ⟨fun _ _ ne => distinct ne,(mk_set_le _).trans (count_sequences
    (count_sequences (size (aleph0_lt_aleph_one.le.trans big) pow) pow) pow)⟩

end Cohen

end InfinitaryCombinatorics.Forcing
