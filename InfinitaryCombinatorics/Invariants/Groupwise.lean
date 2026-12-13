import InfinitaryCombinatorics.Invariants.Tower

namespace InfinitaryCombinatorics.Invariants
open Set Cardinal

/-- Thin an infinite set with prescribed gaps. -/
theorem thin_gaps {s : Set ℕ} (hs : s.Infinite) (g : ℕ → ℕ) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ range a ⊆ s ∧ ∀ i, g (a i) < a (i+1) := by
  choose next hn ht using fun n => infinite_exists_gt hs (max n (g n))
  let a : ℕ → ℕ := Nat.rec (next 0) (fun _ x => next x)
  refine ⟨a,strictMono_nat_of_lt_succ (fun n => (le_max_left _ _).trans_lt (ht (a n))),
    range_subset_iff.mpr ?_,fun n => (le_max_right _ _).trans_lt (ht (a n))⟩
  rintro (_|i)
  · exact hn 0
  · exact hn (a i)

/-- Transport a dense open family into the cone below the range of an injection. -/
def pullDense (f : ℕ → ℕ) (D : Set (Set ℕ)) := {s : Set ℕ | f '' s ∈ D}

theorem DenseOpen.pull {D} (hd : DenseOpen D) {f : ℕ → ℕ} (hf : Function.Injective f) :
    DenseOpen (pullDense f D) := by
  refine ⟨fun x hx h => hd.1 _ hx (h.image f),?_,?_⟩
  · intro x hx y hy h
    apply hd.2.1 _ hx _ (hy.image hf.injOn)
    apply (h.image f).subset
    rintro _ ⟨⟨z,hz,rfl⟩,hn⟩
    exact ⟨z,⟨hz,fun he => hn (mem_image_of_mem f he)⟩,rfl⟩
  · intro x hx
    obtain ⟨y,hy,hs⟩ := hd.2.2 _ (hx.image hf.injOn)
    refine ⟨f ⁻¹' y,?_,?_⟩
    · change f '' (f ⁻¹' y) ∈ D
      rwa [image_preimage_eq_of_subset (hs.trans (image_subset_range _ _))]
    · intro z hz
      obtain ⟨w,hw,he⟩ := hs hz
      exact hf he ▸ hw

def DistributesBelow (κ : Cardinal.{0}) :=
  ∀ A : Set (Set (Set ℕ)), #A < κ → (∀ D ∈ A, DenseOpen D) →
    ∀ x : Set ℕ, x.Infinite → ∃ y : Set ℕ, y.Infinite ∧ y ⊆ x ∧ ∀ D ∈ A, y ∈ D

theorem distributes_iff (κ : Cardinal.{0}) :
    DistributesBelow κ ↔ κ ≤ distributivityNumber := by
  constructor
  · intro h
    obtain ⟨A,ha,e⟩ := minimumSize_attained ⟨_,splitting_distributivity R0.splitting_univ⟩
    apply le_of_not_gt
    intro hk
    obtain ⟨y,hy,_,hm⟩ := h A (e.trans_lt hk) ha.1 _ infinite_univ
    exact ha.2 ⟨y,hy,hm⟩
  · intro h A hc hd x hx
    obtain ⟨f,hf,hs,_⟩ := thin_gaps hx id
    have hw : ¬ DistributivityWitness (pullDense f '' A) := fun hw =>
      (hc.trans_le h).not_ge ((minimumSize_le hw).trans mk_image_le)
    have he : ∃ y : Set ℕ, y.Infinite ∧ ∀ D ∈ pullDense f '' A, y ∈ D := by
      by_contra hn
      exact hw ⟨forall_mem_image.mpr (fun D hm => (hd D hm).pull hf.injective),hn⟩
    obtain ⟨y,hy,hm⟩ := he
    exact ⟨_,hy.image hf.injective.injOn,(image_subset_range _ _).trans hs,
      fun _ he => hm _ (mem_image_of_mem _ he)⟩
def blocks (f : ℕ → ℕ) (a : Set ℕ) : Set ℕ :=
  {m | ∃ n ∈ a, f n ≤ m ∧ m < f (n+1)}

def GroupwiseDense (D : Set (Set ℕ)) : Prop :=
  (∀ x ∈ D, Set.Infinite x) ∧
  (∀ x ∈ D, ∀ y : Set ℕ, y.Infinite → AlmostSubset y x → y ∈ D) ∧
  ∀ f : ℕ → ℕ, StrictMono f → ∃ a : Set ℕ, a.Infinite ∧ blocks f a ∈ D

def GroupwiseWitness (F : Set (Set (Set ℕ))) :=
  (∀ D ∈ F, GroupwiseDense D) ∧ ¬ ∃ x : Set ℕ, x.Infinite ∧ ∀ D ∈ F, x ∈ D

noncomputable def groupwiseDensityNumber := minimumSize GroupwiseWitness

theorem GroupwiseDense.dense {D} (h : GroupwiseDense D) : DenseOpen D := by
  refine ⟨h.1,h.2.1,fun x hx => ?_⟩
  obtain ⟨f,hf,hs,_⟩ := thin_gaps hx id
  obtain ⟨a,ha,hm⟩ := h.2.2 f hf
  have he : f '' a ⊆ blocks f a := by
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨i,hi,le_rfl,hf (Nat.lt_succ_self _)⟩
  exact ⟨_,h.2.1 _ hm _ (ha.image hf.injective.injOn) (almostSubset_of_subset he),
    (image_subset_range _ _).trans hs⟩

def misses (g : ℕ → ℕ) :=
  {s : Set ℕ | s.Infinite ∧ ∀ N, ∃ n ≥ N, ∀ m ∈ s, n ≤ m → g n < m}

theorem misses_groupwise (g : ℕ → ℕ) : GroupwiseDense (misses g) := by
  refine ⟨fun _ h => h.1,?_,?_⟩
  · intro x hx y hy h
    obtain ⟨k,hk⟩ := almostSubset_iff_eventually.mp h
    refine ⟨hy,fun N => ?_⟩
    obtain ⟨n,hn,hm⟩ := hx.2 (max N k)
    exact ⟨n,(le_max_left _ _).trans hn,fun m e l =>
      hm m (hk m (((le_max_right _ _).trans hn).trans l) e) l⟩
  · intro f hf
    obtain ⟨a,ha,_,hg⟩ := thin_gaps infinite_univ (fun i => g (f (i+1)))
    have hi := infinite_range_of_injective ha.injective
    refine ⟨range a,hi,?_,fun N => ?_⟩
    · apply (hi.image hf.injective.injOn).mono
      rintro _ ⟨i,hi,rfl⟩
      exact ⟨i,hi,le_rfl,hf (Nat.lt_succ_self _)⟩
    · refine ⟨f (a N + 1),((ha.id_le N).trans (Nat.le_succ _)).trans (hf.id_le _),?_⟩
      rintro m ⟨_,⟨i,rfl⟩,hl,hr⟩ hn
      have h : N < i := lt_of_not_ge fun he =>
        hr.not_ge (le_trans (hf.monotone (Nat.succ_le_succ (ha.monotone he))) hn)
      exact (hg N).trans_le ((ha.monotone h).trans ((hf.id_le _).trans hl))

theorem groupwise_bounds :
    distributivityNumber ≤ groupwiseDensityNumber ∧ groupwiseDensityNumber ≤ dominatingNumber := by
  obtain ⟨D,hd,e⟩ := exists_minimum_dominating
  have h : GroupwiseWitness (misses '' D) := by
    refine ⟨forall_mem_image.mpr (fun _ _ => misses_groupwise _),?_⟩
    rintro ⟨x,hx,hD⟩
    choose f hm hl using infinite_tail_point hx
    obtain ⟨g,hg,N,hN⟩ := hd f
    obtain ⟨n,hn,hk⟩ := (hD _ (mem_image_of_mem _ hg)).2 N
    exact (hk _ (hm n) (hl n)).not_ge (hN n hn)
  obtain ⟨F,hF,he⟩ := minimumSize_attained ⟨_,h⟩
  have hw : DistributivityWitness F := ⟨fun _ h => (hF.1 _ h).dense,hF.2⟩
  exact ⟨(minimumSize_le hw).trans_eq he,(minimumSize_le h).trans (mk_image_le.trans_eq e)⟩

def spaced (f : ℕ → ℕ) :=
  {s : Set ℕ | s.Infinite ∧ ∃ N, ∀ i ∈ s, N ≤ i → ∀ j ∈ s, i < j → ∀ k ≤ i, f k < j}

theorem spaced_dense (f : ℕ → ℕ) : DenseOpen (spaced f) := by
  refine ⟨fun _ h => h.1,?_,?_⟩
  · intro x hx y hy h
    obtain ⟨n,hn⟩ := almostSubset_iff_eventually.mp h
    obtain ⟨m,hm⟩ := hx.2
    refine ⟨hy,max n m,fun i hi h' j hj he => ?_⟩
    have l := (le_max_left _ _).trans h'
    exact hm _ (hn _ l hi) ((le_max_right _ _).trans h') _ (hn _ (l.trans he.le) hj) he
  · intro x hx
    obtain ⟨a,ha,hs,h⟩ := thin_gaps hx (fun i => (Finset.range (i+1)).sup f)
    refine ⟨_,⟨infinite_range_of_injective ha.injective,0,?_⟩,hs⟩
    rintro _ ⟨i,rfl⟩ _ _ ⟨j,rfl⟩ he k hk
    have l := ha.lt_iff_lt.mp he
    exact (Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans_lt
      ((h i).trans_le (ha.monotone l))

theorem distributivity_le_bounding : distributivityNumber ≤ boundingNumber := by
  obtain ⟨F,hF,e⟩ := (show boundingNumber ∈ unboundedCardinals from
    csInf_mem unboundedCardinals_nonempty)
  have hw : DistributivityWitness (spaced '' F) := by
    refine ⟨forall_mem_image.mpr (fun _ _ => spaced_dense _),?_⟩
    rintro ⟨x,hx,hD⟩
    choose a ha hb using fun n => infinite_exists_gt hx n
    refine hF ⟨fun n => a (a n),fun f hf => ?_⟩
    obtain ⟨N,hN⟩ := (hD _ (mem_image_of_mem _ hf)).2
    exact ⟨N,fun i hi => (hN _ (ha i) (hi.trans (hb i).le) _ (ha _) (hb _) _ (hb i).le).le⟩
  exact (minimumSize_le hw).trans (mk_image_le.trans_eq e)

end InfinitaryCombinatorics.Invariants
