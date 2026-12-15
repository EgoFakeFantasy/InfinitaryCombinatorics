import InfinitaryCombinatorics.MAD.KatetovDescent

/-!
# Counting MAD representatives of Katětov cones

Hrušák–García Ferreira, *Ordering MAD families a la Katětov*,
Lemma 2.6 (the existing `mad_card_of_katetov`) and Proposition 2.7,
p. 1340. We count families, not quotient degrees.
-/
namespace InfinitaryCombinatorics.MADTheory.KatetovCones
open Set Cardinal Invariants SetIdeal
variable {A B : Set (Set ℕ)}

def above (A : Set (Set ℕ)) :=
  {B : Set (Set ℕ) | MAD B ∧ Katetov (generatedIdeal A) (generatedIdeal B)}

def below (A : Set (Set ℕ)) :=
  {B : Set (Set ℕ) | MAD B ∧ Katetov (generatedIdeal B) (generatedIdeal A)}

def equivalent (A : Set (Set ℕ)) := above A ∩ below A

/-- Two disjoint infinite subrows with no finite remainder. -/
theorem split {a : Set ℕ} (h : a.Infinite) :
    ∃ P, MaximalOn P a ∧ P.Finite ∧ a ∉ P ∧ a ⊆ ⋃₀ P := by
  obtain ⟨s,_,l,r⟩ := R0.splitting_univ a h
  let P : Set (Set ℕ) := {a ∩ s,a \ s}
  have ad : ADFamily P := by
    constructor
    · intro b hb
      rcases (mem_insert_iff.mp hb) with rfl | m
      · exact l
      exact (mem_singleton_iff.mp m).symm ▸ r
    intro b hb c hc ne
    apply (finite_empty).subset
    intro n hn
    rcases mem_insert_iff.mp hb with rfl | hb <;> rcases mem_insert_iff.mp hc with rfl | hc
    · exact (ne rfl).elim
    · rw [mem_singleton_iff.mp hc] at hn
      exact (hn.2.2 hn.1.2).elim
    · rw [mem_singleton_iff.mp hb] at hn
      exact (hn.1.2 hn.2.2).elim
    exact (ne ((mem_singleton_iff.mp hb).trans (mem_singleton_iff.mp hc).symm)).elim
  have sm : P.Finite := (finite_singleton _).insert _
  have sub : ∀ p ∈ P, p ⊆ a := by
    intro p m
    rcases mem_insert_iff.mp m with rfl | m
    · exact inter_subset_left
    rw [mem_singleton_iff.mp m]
    exact diff_subset
  have cov : a ⊆ ⋃₀ P := by
    intro n hn
    by_cases m : n ∈ s
    · exact mem_sUnion.mpr ⟨_,mem_insert _ _,hn,m⟩
    exact mem_sUnion.mpr ⟨_,Or.inr (mem_singleton _),hn,m⟩
  refine ⟨P,finite_cover_maximalOn ad sm sub (by rw [diff_eq_empty.mpr cov]; exact finite_empty),
    sm,?_,cov⟩
  intro m
  rcases mem_insert_iff.mp m with e | e
  · obtain ⟨n,hn,hns⟩ := r.nonempty
    exact hns ((show n ∈ a ∩ s by rw [← e]; exact hn).2)
  obtain ⟨n,hn,hns⟩ := l.nonempty
  exact (show n ∈ a \ s by rw [← mem_singleton_iff.mp e]; exact hn).2 hns

/-- Every subset of the old rows can be recovered exactly from a new
MAD family with the same generated ideal. Modulo-finite perturbations
of a fixed row are not needed. -/
theorem code (ha : MAD A) (T : Set A) :
    ∃ U ∈ equivalent A, ∀ a : A, a.val ∈ U ↔ a ∈ T := by
  classical
  have localChoice (a) (m : a ∈ A) :
      ∃ P, MaximalOn P a ∧ P.Finite ∧ (a ∈ P ↔ (⟨a,m⟩ : A) ∈ T) ∧ a ⊆ ⋃₀ P := by
    by_cases h : (⟨a,m⟩ : A) ∈ T
    · exact ⟨{a},KatetovSum.singleton_maximal (ha.1.2.1 _ m),finite_singleton _,
        iff_of_true (mem_singleton _) h,fun x hx => mem_sUnion.mpr ⟨a,mem_singleton _,hx⟩⟩
    obtain ⟨P,hp,f,n,c⟩ := split (ha.1.2.1 _ m)
    exact ⟨P,hp,f,iff_of_false n h,c⟩
  choose! P hp fin read cover using localChoice
  let U := refinement A P
  have hm : MAD U := refinement_mad ha hp
  have lo : Katetov (generatedIdeal U) (generatedIdeal A) :=
    ⟨id,(refinement_rows hp).identity ha⟩
  have hi : Katetov (generatedIdeal A) (generatedIdeal U) := by
    refine ⟨id,generated_below_of_small (generated_admissible hm.1) ?_⟩
    intro a m
    refine ⟨P a,fin a m,fun _ h => mem_refinement.mpr ⟨a,m,h⟩,almostSubset_of_subset ?_⟩
    rw [← sUnion_eq_biUnion]
    exact cover a m
  refine ⟨U,⟨⟨hm,hi⟩,hm,lo⟩,fun a => ?_⟩
  constructor
  · intro h
    obtain ⟨b,m,n⟩ := mem_refinement.mp h
    have eq : a.val = b := by
      by_contra ne
      exact ha.1.2.1 _ a.property ((ha.1.2.2 _ a.property _ m ne).subset
        (fun _ hx => ⟨hx,(hp b m).2.1 _ n hx⟩))
    rw [← eq] at n
    exact (read _ a.property).mp n
  exact fun h => mem_refinement.mpr ⟨a.val,a.property,(read _ a.property).mpr h⟩

theorem equivalent_lower (ha : MAD A) : 2 ^ #A ≤ #(equivalent A) := by
  choose f m h using code ha
  let F (T : Set A) : equivalent A := ⟨f T,m T⟩
  have inj : Function.Injective F := by
    intro T S e
    have eq : f T = f S := congrArg Subtype.val e
    ext a
    rw [← h T,← h S,eq]
  rw [← mk_set]
  exact mk_le_of_injective inj

theorem above_upper (ha : MAD A) : #(above A) ≤ 2 ^ #A := by
  classical
  have cover : above A ⊆ range (fun f : A → Set ℕ => range f) := by
    rintro B ⟨hb,h⟩
    obtain ⟨e⟩ := (Cardinal.le_def B A).mp (mad_card_of_katetov ha hb.1.2 h)
    letI : Nonempty B := hb.1.1.nonempty.to_subtype
    let q := Function.invFun e
    have sur : Function.Surjective q := Function.invFun_surjective e.injective
    refine ⟨fun i => (q i).val,Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨i,rfl⟩
      exact (q i).property
    intro x hx
    obtain ⟨i,hi⟩ := sur ⟨x,hx⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  have le : ℵ₀ ≤ #A := aleph0_le_mk_iff.mpr ha.1.1.to_subtype
  apply (mk_le_mk_of_subset cover).trans
  apply mk_range_le.trans
  rw [mk_arrow]
  simp only [lift_id,mk_set,mk_nat,← power_mul,mul_eq_max le_rfl le,max_eq_right le,le_refl]

/-- Proposition 2.7(1). -/
theorem upper_and_equivalence_size (ha : MAD A) :
    #(equivalent A) = 2 ^ #A ∧ #(above A) = 2 ^ #A := by
  have sub : #(equivalent A) ≤ #(above A) := mk_le_mk_of_subset inter_subset_left
  exact ⟨le_antisymm (sub.trans (above_upper ha)) (equivalent_lower ha),
    le_antisymm (above_upper ha) ((equivalent_lower ha).trans sub)⟩

/-- Proposition 2.7(2). -/
theorem below_size (ha : MAD A) : #(below A) = 2 ^ 𝔠 := by
  obtain ⟨B,hb,e,r⟩ := KatetovSum.wide ha
  have h : Katetov (generatedIdeal B) (generatedIdeal A) := ⟨id,r.identity ha⟩
  have sub : equivalent B ⊆ below A := fun _ m => ⟨m.2.1,m.2.2.trans h⟩
  refine le_antisymm ?_ ?_
  · simpa only [mk_set,mk_nat,two_power_aleph0] using mk_set_le (below A)
  rw [← e]
  exact (equivalent_lower hb).trans (mk_le_mk_of_subset sub)

end InfinitaryCombinatorics.MADTheory.KatetovCones
