import InfinitaryCombinatorics.Invariants.Relational
import InfinitaryCombinatorics.Invariants.Groupwise

/-! Cofinality bounds for a transitive relation. Decompose the least
witness into small initial segments. At a dominating witness choose a
challenge missed by each segment. At an unbounded witness choose a
response bounding each segment. -/
namespace InfinitaryCombinatorics.Invariants
open Set Cardinal
universe u
namespace Relational
variable {X : Type u} {R : X → X → Prop}

theorem bounded_small {s : Set X} (h : #s < bounding R) :
    ∃ y, ∀ x ∈ s, R x y :=
  Classical.byContradiction fun hn => h.not_ge (minimumSize_le (P := Unbounded R) hn)

/-- Decompose a witness into small pieces indexed by its cofinality. -/
theorem small_pieces {F : Set X} {κ : Cardinal.{u}} (he : #F = κ) (hk : ℵ₀ ≤ κ) :
    ∃ S : Set κ.ord.ToType, #S = κ.ord.cof ∧ ∃ D : S → Set X,
      (∀ i, #(D i) < κ) ∧ ∀ f ∈ F, ∃ i, f ∈ D i := by
  obtain ⟨e⟩ := Cardinal.eq.mp ((mk_ord_toType κ).trans he.symm)
  obtain ⟨S,hs,hc⟩ := Order.exists_cof_eq (α := κ.ord.ToType)
  rw [Ordinal.cof_toType] at hc
  refine ⟨S,hc,fun i => (fun x => (e x).val) '' Iic i.val, fun i => ?_, ?_⟩
  · apply mk_image_le.trans_lt
    exact (mk_Iic_lt i.val (by rw [mk_ord_toType, Ordinal.type_toType])
      (by rw [mk_ord_toType]; exact hk)).trans_eq (mk_ord_toType κ)
  · intro f hf
    obtain ⟨x,hx,hle⟩ := hs (e.symm ⟨f,hf⟩)
    exact ⟨⟨x,hx⟩,_,hle,congrArg Subtype.val (e.apply_symm_apply ⟨f,hf⟩)⟩

private theorem decompose {s : Set X} {κ : Cardinal.{u}} (h : #s = κ) (hi : ℵ₀ ≤ κ) :
    ∃ A : Set (Set X), #A ≤ κ.ord.cof ∧ (∀ a ∈ A, #a < κ) ∧ s ⊆ ⋃₀ A := by
  obtain ⟨S,hs,D,hd,hcov⟩ := small_pieces h hi
  refine ⟨range D,mk_range_le.trans_eq hs,forall_mem_range.mpr hd,fun x hx => ?_⟩
  obtain ⟨i,he⟩ := hcov x hx
  exact ⟨D i,mem_range_self i,he⟩

theorem bounding_regular (ht : ∀ {x y z}, R x y → R y z → R x z)
    (hu : ∃ s, Unbounded R s) (hi : ℵ₀ ≤ bounding R) : (bounding R).IsRegular := by
  refine ⟨hi,le_of_not_gt fun h => ?_⟩
  obtain ⟨s,hs,he⟩ := minimumSize_attained hu
  obtain ⟨A,ha,hl,hc⟩ := decompose he hi
  choose f hf using fun a : A => bounded_small (hl _ a.property)
  obtain ⟨y,hy⟩ := bounded_small (R := R) (s := range f)
    (mk_range_le.trans_lt (ha.trans_lt h))
  refine hs ⟨y,fun x hx => ?_⟩
  obtain ⟨a,hm,hx'⟩ := hc hx
  exact ht (hf ⟨a,hm⟩ x hx') (hy _ (mem_range_self _))

theorem bounding_le_cof_dominating (ht : ∀ {x y z}, R x y → R y z → R x z)
    (hd : ∃ s, Dominates R s) (hi : ℵ₀ ≤ dominating R) :
    bounding R ≤ (dominating R).ord.cof := by
  obtain ⟨s,hs,he⟩ := minimumSize_attained hd
  obtain ⟨A,ha,hl,hc⟩ := decompose he hi
  have miss (a : A) : ∃ x, ∀ y ∈ a.val, ¬ R x y := by
    by_contra! hn
    exact (hl _ a.property).not_ge (minimumSize_le (P := Dominates R) hn)
  choose f hf using miss
  by_contra! h
  obtain ⟨y,hy⟩ := bounded_small (R := R) (s := range f)
    (mk_range_le.trans_lt (ha.trans_lt h))
  obtain ⟨z,hz,h'⟩ := hs y
  obtain ⟨a,hm,hz'⟩ := hc hz
  exact hf ⟨a,hm⟩ z hz' (ht (hy _ (mem_range_self _)) h')

end Relational

theorem boundingNumber_regular : boundingNumber.IsRegular := by
  obtain ⟨_,s,hs,_⟩ := unboundedCardinals_nonempty
  exact Relational.bounding_regular (R := EventuallyLE) EventuallyLE.trans ⟨s,hs⟩
    aleph0_lt_boundingNumber.le

theorem boundingNumber_le_cof_dominatingNumber :
    boundingNumber ≤ dominatingNumber.ord.cof :=
  Relational.bounding_le_cof_dominating (R := EventuallyLE) EventuallyLE.trans
    ⟨_,dominating_univ⟩ (aleph0_lt_boundingNumber.le.trans bounding_le_dominating)

theorem distributivity_regular : distributivityNumber.IsRegular := by
  have hi : ℵ₀ ≤ distributivityNumber := (aleph_one_le_iff.mp pseudo_bounds.1).le.trans
    (tower_bounds.1.trans tower_bounds.2)
  refine ⟨hi,le_of_not_gt fun h => ?_⟩
  obtain ⟨D,hd,e⟩ := minimumSize_attained ⟨_,splitting_distributivity R0.splitting_univ⟩
  obtain ⟨A,ha,hl,hc⟩ := Relational.decompose e hi
  let f (a : Set (Set (Set ℕ))) := {x : Set ℕ | x.Infinite ∧ ∀ d ∈ a ∩ D, x ∈ d}
  have hf (a) (hm : a ∈ A) : DenseOpen (f a) := by
    refine ⟨fun _ h => h.1,?_,?_⟩
    · intro x hx y hy hs
      exact ⟨hy,fun d he => (hd.1 d he.2).2.1 x (hx.2 d he) y hy hs⟩
    · intro x hx
      obtain ⟨y,hy,he,hm'⟩ := (distributes_iff _).mpr (le_refl distributivityNumber)
        (a ∩ D) ((mk_le_mk_of_subset inter_subset_left).trans_lt (hl a hm))
        (fun _ h => hd.1 _ h.2) x hx
      exact ⟨y,⟨hy,hm'⟩,he⟩
  have hw : DistributivityWitness (f '' A) := by
    refine ⟨forall_mem_image.mpr hf,?_⟩
    rintro ⟨x,hx,hm⟩
    refine hd.2 ⟨x,hx,fun d he => ?_⟩
    obtain ⟨a,ha',hda⟩ := hc he
    exact (hm _ (mem_image_of_mem _ ha')).2 d ⟨hda,he⟩
  exact h.not_ge ((minimumSize_le hw).trans (mk_image_le.trans ha))

theorem tower_regular : towerNumber.IsRegular := by
  have hi : ℵ₀ ≤ towerNumber := (aleph_one_le_iff.mp pseudo_bounds.1).le.trans tower_bounds.1
  refine ⟨hi,le_of_not_gt fun h => ?_⟩
  obtain ⟨D,hd,_⟩ := tower_of_dense (splitting_distributivity R0.splitting_univ)
  obtain ⟨T,hT,e⟩ := minimumSize_attained ⟨_,hd⟩
  obtain ⟨⟨I,l,w,t,ht,rfl⟩,hn⟩ := hT
  have inj : Function.Injective t := by
    intro i j he
    rcases lt_trichotomy i j with k|k|k
    · exact ((ht.2 i j k).2 (by rw [he]; exact .refl _)).elim
    · exact k
    · exact ((ht.2 j i k).2 (by rw [he]; exact .refl _)).elim
  have hI : #I = towerNumber := (mk_range_eq t inj).symm.trans e
  have bound (a : Set I) (hc : #a < towerNumber) : ∃ i, ∀ j ∈ a, j < i := by
    by_contra! he
    let u (i : a) := t i.val
    have hu : TowerChain u := ⟨fun i => ht.1 _,fun i j hij => ht.2 _ _ hij⟩
    apply hc.not_ge
    have hw : Tower (range u) := by
      refine ⟨⟨a,inferInstance,inferInstance,u,hu,rfl⟩,?_⟩
      rintro ⟨x,hx,hsub⟩
      refine hn ⟨x,hx,?_⟩
      rintro _ ⟨i,rfl⟩
      obtain ⟨j,hj,hij⟩ := he i
      have k := hsub _ (mem_range_self (f := u) ⟨j,hj⟩)
      rcases hij.eq_or_lt with rfl|hij
      · exact k
      · exact k.trans (ht.2 i j hij).1
    exact (minimumSize_le hw).trans mk_range_le
  obtain ⟨A,ha,hl,hc⟩ := Relational.decompose ((mk_univ (α := I)).trans hI) hi
  choose f hf using fun a : A => bound a.val (hl _ a.property)
  obtain ⟨i,hi⟩ := bound (range f) (mk_range_le.trans_lt (ha.trans_lt h))
  obtain ⟨a,hm,him⟩ := hc (mem_univ i)
  exact (hf ⟨a,hm⟩ i him).not_ge (hi _ (mem_range_self _)).le

end InfinitaryCombinatorics.Invariants
