import InfinitaryCombinatorics.MAD.SeparabilityCore
import InfinitaryCombinatorics.MAD.Ideal

/-!
# The Shelah–Steprāns property: one row versus countably many

Brendle–Guzmán–Hrušák–Raghavan, *Combinatorial properties of MAD families*
(arXiv:2206.14936, Definition 7, Proposition 12 and Lemma 17). Instead of
numbering all finite products of choices, use a finite initial segment of
the countable carrier as a simultaneous bound for the earlier choices
and the current row's transversal test. No game determinacy is used.
-/

namespace InfinitaryCombinatorics
open Set
universe u
variable {X : Type u} {A : Set (Set X)}

namespace SetIdeal
variable {J : SetIdeal X}

/-- Positive sets of the finite-set lift: the *whole* finite set avoids b. -/
def FinPositive (J : SetIdeal X) (F : Set (Set X)) : Prop :=
  (∀ s ∈ F, s.Finite ∧ s.Nonempty) ∧
    ∀ b : Set X, J.Small (· ∈ b) → ∃ s ∈ F, Disjoint s b

/-- Definition 7 in the equivalent containment form. -/
def ShelahSteprans (J : SetIdeal X) : Prop :=
  ∀ F, FinPositive J F → ∃ b : Set X, J.Small (· ∈ b) ∧ {s ∈ F | s ⊆ b}.Infinite

theorem shelahSteprans_iff_union : ShelahSteprans J ↔
    ∀ F, FinPositive J F → ∃ Y ⊆ F, Y.Infinite ∧ J.Small (· ∈ ⋃₀ Y) := by
  constructor
  · intro h F hf
    obtain ⟨b,hb,hi⟩ := h F hf
    exact ⟨_,sep_subset _ _,hi,J.subset_small hb
      (fun _ ⟨_,hs,hx⟩ => hs.2 hx)⟩
  · intro h F hf
    obtain ⟨Y,hy,hi,hs⟩ := h F hf
    exact ⟨_,hs,hi.mono fun _ hm => ⟨hy hm,subset_sUnion_of_mem hm⟩⟩

/-- Even when not made part of the ideal structure, all finite sets are small. -/
theorem ShelahSteprans.small_finite (h : ShelahSteprans J) {s : Set X} (hs : s.Finite) :
    J.Small (· ∈ s) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact J.empty_small
  | @insert i a _ _ ih =>
    rw [← singleton_union]
    refine J.union_small ?_ ih
    by_contra hn
    have hp : FinPositive J {{i}} := by
      refine ⟨by rintro _ rfl; exact ⟨finite_singleton _,singleton_nonempty _⟩,
        fun b hb => ⟨{i},rfl,disjoint_left.mpr ?_⟩⟩
      rintro _ rfl hy
      exact hn (J.subset_small hb fun _ h' => (mem_singleton_iff.mp h').symm ▸ hy)
    obtain ⟨_,_,hi⟩ := h _ hp
    exact hi ((finite_singleton _).subset (sep_subset _ _))

theorem FinPositive.avoid (h : FinPositive J A) {b : Set X} (hb : J.Small (· ∈ b)) :
    FinPositive J {s ∈ A | Disjoint s b} := by
  refine ⟨fun _ hs => h.1 _ hs.1, fun t ht => ?_⟩
  obtain ⟨s,hs,hd⟩ := h.2 (b ∪ t) (J.union_small hb ht)
  exact ⟨s,⟨hs,hd.mono_right subset_union_left⟩,hd.mono_right subset_union_right⟩

variable [Countable X]

/-- The packing step behind Proposition 12. Even one lift per row must
be possible with the *same* ideal member. -/
theorem ShelahSteprans.select_nat (h : ShelahSteprans J) (F : ℕ → Set (Set X))
    (hf : ∀ n, FinPositive J (F n)) :
    ∃ b : Set X, J.Small (· ∈ b) ∧ ∀ n, ∃ s ∈ F n, s ⊆ b := by
  classical
  by_contra hn
  have miss (b : Set X) (hb : J.Small (· ∈ b)) :
      ∃ n, ∀ s ∈ F n, ¬ s ⊆ b := by
    by_contra! he
    exact hn ⟨b,hb,he⟩
  obtain ⟨e,he⟩ := Countable.exists_injective_nat X
  let L (m : ℕ) := e ⁻¹' Iic m
  have hl (m : ℕ) : (L m).Finite := (finite_le_nat m).preimage he.injOn
  let T := {s : Set X | s.Nonempty ∧ ∃ n m : ℕ, s ⊆ L m ∧
    (∀ j < n, ∃ t ∈ F j, t ⊆ s) ∧
    ∀ t ∈ F n, t ⊆ L m → (s ∩ t).Nonempty}
  have ht : FinPositive J T := by
    constructor
    · rintro s ⟨hs,_,m,hm,_⟩
      exact ⟨(hl m).subset hm,hs⟩
    intro b hb
    obtain ⟨n,hn⟩ := miss _ hb
    choose t hm hd using fun j => (hf j).2 _ hb
    have hfin := (finite_le_nat n).biUnion (fun j _ => ((hf j).1 _ (hm j)).1)
    obtain ⟨m,hbound⟩ := (hfin.image e).bddAbove
    have sub (j : ℕ) (hj : j ≤ n) : t j ⊆ L m \ b := fun x hx =>
      ⟨hbound (mem_image_of_mem _ (mem_iUnion₂.mpr ⟨j,hj,hx⟩)),
        disjoint_left.mp (hd j) hx⟩
    refine ⟨L m \ b,⟨(((hf n).1 _ (hm n)).2.mono (sub n le_rfl)),n,m,diff_subset,
      fun j hj => ⟨_,hm j,sub _ hj.le⟩,?_⟩,disjoint_sdiff_left⟩
    intro a ha hs
    obtain ⟨x,hx,hxb⟩ := not_subset.mp (hn _ ha)
    exact ⟨x,⟨hs hx,hxb⟩,hx⟩
  obtain ⟨b,hb,hi⟩ := h _ ht
  obtain ⟨N,hN⟩ := miss _ hb
  choose t hm hd using fun i => (hf i).2 _ hb
  have hfin := (finite_le_nat N).biUnion (fun i _ => ((hf i).1 _ (hm i)).1)
  obtain ⟨M,hbound⟩ := (hfin.image e).bddAbove
  apply hi
  apply (hl M).finite_subsets.subset
  rintro s ⟨⟨_,n,m,hs,first,last⟩,hsb⟩
  have hn : n ≤ N := by
    by_contra! hlt
    obtain ⟨a,ha,hsub⟩ := first N hlt
    exact hN _ ha (hsub.trans hsb)
  have hlt : m < M := by
    by_contra! he
    obtain ⟨x,hx,hxt⟩ := last (t n) (hm n) fun x hx =>
      le_trans (hbound (mem_image_of_mem _ (mem_iUnion₂.mpr ⟨n,hn,hx⟩))) he
    exact disjoint_left.mp (hd n) hxt (hsb hx)
  exact fun _ hx => le_trans (hs hx) hlt.le

/-- Countable selection, including the empty index type. -/
theorem ShelahSteprans.select {ι : Type*} [Countable ι] (h : ShelahSteprans J)
    (F : ι → Set (Set X)) (hf : ∀ i, FinPositive J (F i)) :
    ∃ b : Set X, J.Small (· ∈ b) ∧ ∀ i, ∃ s ∈ F i, s ⊆ b := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨∅,J.empty_small,fun i => isEmptyElim i⟩
  obtain ⟨f,hs⟩ := exists_surjective_nat ι
  obtain ⟨b,hb,hh⟩ := h.select_nat (F ∘ f) (fun _ => hf _)
  refine ⟨b,hb,fun i => ?_⟩
  obtain ⟨n,rfl⟩ := hs i
  exact hh n

/-- Lemma 17. Each row contributes infinitely many distinct finite subsets. -/
theorem ShelahSteprans.simultaneous {ι : Type*} [Countable ι] (h : ShelahSteprans J)
    (F : ι → Set (Set X)) (hf : ∀ i, FinPositive J (F i)) :
    ∃ b : Set X, J.Small (· ∈ b) ∧ ∀ i, {s ∈ F i | s ⊆ b}.Infinite := by
  obtain ⟨e,he⟩ := Countable.exists_injective_nat X
  let L (m : ℕ) := e ⁻¹' Iic m
  have hl (m : ℕ) : (L m).Finite := (finite_le_nat m).preimage he.injOn
  obtain ⟨b,hb,hh⟩ := h.select (fun i : ι × ℕ => {s ∈ F i.1 | Disjoint s (L i.2)})
    fun i => (hf i.1).avoid (h.small_finite (hl i.2))
  refine ⟨b,hb,fun i hfin => ?_⟩
  obtain ⟨m,hm⟩ := ((hfin.sUnion fun _ hs => ((hf i).1 _ hs.1).1).image e).bddAbove
  obtain ⟨s,⟨hs,hd⟩,he'⟩ := hh (i,m)
  obtain ⟨x,hx⟩ := ((hf i).1 _ hs).2
  exact disjoint_left.mp hd hx (hm (mem_image_of_mem _ (show x ∈ ⋃₀ {s ∈ F i | s ⊆ b} from
    ⟨s,⟨hs,he'⟩,hx⟩)))

theorem shelahSteprans_iff_simultaneous : ShelahSteprans J ↔
    ∀ F : ℕ → Set (Set X), (∀ n, FinPositive J (F n)) →
      ∃ b : Set X, J.Small (· ∈ b) ∧ ∀ n, {s ∈ F n | s ⊆ b}.Infinite := by
  refine ⟨fun h => fun _ hf => h.simultaneous _ hf,fun h F hf => ?_⟩
  obtain ⟨b,hb,hh⟩ := h (fun _ => F) (fun _ => hf)
  exact ⟨b,hb,hh 0⟩

/-- The singleton rows turn the simultaneous finite-set criterion into
the infinite-intersection form of tightness. -/
theorem ShelahSteprans.infinite_hits {ι : Type*} [Countable ι] (h : ShelahSteprans J)
    (s : ι → Set X) (hs : ∀ i, Positive J (s i)) :
    ∃ b : Set X, J.Small (· ∈ b) ∧ ∀ i, (s i ∩ b).Infinite := by
  let F (i : ι) := (fun x : X => ({x} : Set X)) '' s i
  have hp (i : ι) : FinPositive J (F i) := by
    constructor
    · rintro _ ⟨x,_,rfl⟩
      exact ⟨finite_singleton _,singleton_nonempty _⟩
    intro b hb
    obtain ⟨x,hx,hm⟩ := not_subset.mp (show ¬ s i ⊆ b from fun he =>
      hs i (J.subset_small hb (fun _ hy => he hy)))
    exact ⟨{x},mem_image_of_mem _ hx,disjoint_singleton_left.mpr hm⟩
  obtain ⟨b,hb,hh⟩ := h.simultaneous F hp
  refine ⟨b,hb,fun i he => hh i (he.finite_subsets.subset ?_)⟩
  rintro _ ⟨⟨x,hx,rfl⟩,hsb⟩
  exact subset_inter (singleton_subset_iff.mpr hx) hsb

end SetIdeal

/-- The original family definition is exactly the ideal definition. -/
theorem ss_iff_generated : SS A ↔ SetIdeal.ShelahSteprans (generatedIdeal A) := Iff.rfl

theorem SS.tight [Countable X] (h : SS A) (ha : R0.AlmostDisjoint A) :
    MADTheory.Tight A :=
  ⟨ha,fun s hs => (ss_iff_generated.mp h).infinite_hits s hs⟩

theorem SS.mad [Countable X] (h : SS A) (ha : R0.AlmostDisjoint A) : MAD A :=
  (h.tight ha).weaklyTight.mad

end InfinitaryCombinatorics
