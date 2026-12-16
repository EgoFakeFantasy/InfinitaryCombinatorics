import InfinitaryCombinatorics.MAD.ResidualSampler

/-!
# A CH MAD family not below the density-zero ideal

Brendle–Guzmán–Hrušák–Raghavan, arXiv:2206.14936, Theorem 73.
Every proposed map is dealt with at a countable stage. The same
recursion takes care of maximality: an infinite orthogonal set at
the end would itself supply a Katětov map by injective enumeration.
-/

namespace InfinitaryCombinatorics.MADTheory.Residual
open Set SetIdeal Cardinal BlockDensity

variable {A : Set (Set ℕ)}

theorem stable_past {I : Type} [LinearOrder I] (f : I → Set ℕ) (S : Set I)
    (h : ∀ j ∈ S, Stable (insert (f j) (f '' Iio j))) :
    Stable (f '' S) := by
  classical
  rintro a ⟨F,hF,u,v⟩
  rcases F.eq_empty_or_nonempty with e | ⟨x,m⟩
  · rw [e] at v
    exact room_finite (by simpa [AlmostSubset] using v)
  choose g mem val using fun z : F => u z.property
  haveI : Finite F := hF.to_subtype
  obtain ⟨z,_,maximal⟩ := Set.exists_max_image (univ : Set F) g finite_univ
    ⟨⟨x,m⟩,mem_univ _⟩
  refine h _ (mem z) _ ⟨F,hF,?_,v⟩
  intro y p
  let t : F := ⟨y,p⟩
  rcases (maximal t (mem_univ _)).lt_or_eq with l | l
  · exact Or.inr ⟨g t,l,val t⟩
  exact Or.inl ((val t).symm.trans (congrArg f l))

theorem defeat (ha : ADFamily A) (h : Stable A) (hc : A.Countable) (f : ℕ → ℕ) :
    ∃ z : Set ℕ, ADFamily (insert z A) ∧ Stable (insert z A) ∧
      ¬ KatetovMap (generatedIdeal (insert z A)) densityZero f := by
  by_cases k : KatetovMap (generatedIdeal A) densityZero f
  · obtain ⟨z,_,_,a,s,n⟩ := map_extension h hc ha k
    exact ⟨z,a,s,fun e => n (e z (inIdeal_of_mem (mem_insert _ _)))⟩
  rcases A.eq_empty_or_nonempty with e | ⟨z,m⟩
  · subst A
    obtain ⟨z,_,_,_,a,s⟩ := orthogonal_extension h hc ha (X := univ) infinite_univ (by simp [Orthogonal])
    exact ⟨z,a,s,fun g => k fun _ m => g _ (ideal_grow (subset_insert _ _) m)⟩
  exact ⟨z,by rw [insert_eq_of_mem m]; exact ⟨ha,h,k⟩⟩

/-- Only the countability of the initial segments invokes CH. -/
theorem stable_diagonal (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ D, ADFamily D ∧ Stable D ∧ ¬ Katetov (generatedIdeal D) densityZero := by
  classical
  obtain ⟨q,hq⟩ := continuum_schedule (ℕ → ℕ)
    (by simp only [mk_arrow,lift_id,mk_nat,aleph0_power_aleph0,le_refl])
  let good (i : CIndex) (B : Set (Set ℕ)) (z : Set ℕ) :=
    ADFamily (insert z B) ∧ Stable (insert z B) ∧
      ¬ KatetovMap (generatedIdeal (insert z B)) densityZero (q i)
  have pick (i) (B) : ∃ z, ADFamily B → Stable B → B.Countable → good i B z := by
    by_cases e : ADFamily B ∧ Stable B ∧ B.Countable
    · obtain ⟨z,p⟩ := defeat e.1 e.2.1 e.2.2 (q i)
      exact ⟨z,fun _ _ _ => p⟩
    exact ⟨∅,fun a b c => (e ⟨a,b,c⟩).elim⟩
  let f : CIndex → Set ℕ := wellFounded_lt.fix fun i v =>
    (pick i (range (fun j : Iio i => v j.val j.property))).choose
  let B (i : CIndex) := f '' Iio i
  have ad (S : Set CIndex) (prev : ∀ j ∈ S, good j (B j) (f j)) :
      ADFamily (f '' S) := by
    have em : ADFamily (∅ : Set (Set ℕ)) := by simp [ADFamily]
    have t := ad_past f em S (fun i m => by
      rw [empty_union]
      exact (prev i m).1)
    rwa [empty_union] at t
  have ok (i : CIndex) : good i (B i) (f i) := by
    refine wellFounded_lt.induction (C := fun j => good j (B j) (f j)) i ?_
    intro i ih
    have e : f i = (pick i (B i)).choose := by
      have eq : f i = (pick i (range (fun j : Iio i => f j.val))).choose :=
        WellFounded.fix_eq _ _ _
      rw [show range (fun j : Iio i => f j.val) = f '' Iio i by
        ext x
        exact ⟨fun ⟨j,h⟩ => ⟨_,j.property,h⟩,fun ⟨j,hj,h⟩ => ⟨⟨j,hj⟩,h⟩⟩] at eq
      exact eq
    have sm : #(Iio i) < 𝔠 := lt_ord.mp (Ordinal.typein_lt_self i)
    have count : (B i).Countable :=
      le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp (mk_image_le.trans_lt (sm.trans_eq ch)))
    rw [e]
    exact (pick i (B i)).choose_spec (ad _ ih)
      (stable_past f _ (fun j m => (ih j m).2.1)) count
  refine ⟨f '' univ,ad _ (fun j _ => ok j),
    stable_past f _ (fun j _ => (ok j).2.1),?_⟩
  rintro ⟨g,k⟩
  obtain ⟨i,rfl⟩ := hq g
  exact (ok i).2.2 fun t m => k t (ideal_grow
    (insert_subset (mem_image_of_mem _ (mem_univ i)) (image_mono (subset_univ _))) m)

theorem mad_of_stable (ha : ADFamily A) (h : Stable A)
    (k : ¬ Katetov (generatedIdeal A) densityZero) : MAD A := by
  have hit (x : Set ℕ) (e : x.Infinite) : ∃ a ∈ A, (x ∩ a).Infinite := by
    by_contra no
    let f := Nat.nth x.Mem
    have inj := (Nat.nth_strictMono (p := (· ∈ x)) e).injective
    have orth : x ∈ Orthogonal A := fun a m => not_infinite.mp (fun i => no ⟨a,m,i⟩)
    apply k
    refine ⟨f,?_⟩
    intro t m
    have fin := orthogonal_generated_iff.mpr orth t m
    apply upperRatio_submeasure.finite_exh
    exact (fin.preimage inj.injOn).subset fun i v => ⟨Nat.nth_mem_of_infinite (p := (· ∈ x)) e i,v⟩
  refine ⟨⟨?_,ha⟩,hit⟩
  intro fin
  have inf : (Set.univ \ ⋃₀ A).Infinite := by
    intro small
    have m : InIdeal A Set.univ := ⟨A,fin,Subset.rfl,by rw [← sUnion_eq_biUnion]; exact small⟩
    obtain ⟨i,_,d⟩ := (h Set.univ m).skip 0
    obtain ⟨x,hx⟩ := BlockSeq.live row_grid i
    exact disjoint_left.mp d hx (mem_univ _)
  obtain ⟨a,p,l⟩ := hit _ inf
  exact l (finite_empty.subset fun x m => (m.1.2 ⟨a,p,m.2⟩).elim)

/-- Theorem 73 and the nonempty exceptional subfamily in the near-reduction. -/
theorem density_mad_ch (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ A : Set (Set ℕ), MAD A ∧ ¬ BlockSS A ∧ ¬ Katetov (generatedIdeal A) densityZero ∧
      ∃ E ⊆ A, E.Nonempty ∧ E.Countable ∧ KatetovBlass (generatedIdeal (A \ E)) densityZero := by
  obtain ⟨A,a,h,k⟩ := stable_diagonal ch
  have m := mad_of_stable a h k
  obtain ⟨E,s,c,v⟩ := near_density m
  refine ⟨A,m,h.block_failure,k,E,s,?_,c,v⟩
  by_contra empty
  rw [not_nonempty_iff_eq_empty.mp empty,diff_empty] at v
  exact k v.katetov

end InfinitaryCombinatorics.MADTheory.Residual
