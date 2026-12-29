import InfinitaryCombinatorics.Filters.Saturation

/-!
# Disjoint positive sets in the powerset quotient

We assume actual disjointness. Pairwise small intersections alone do
not justify taking arbitrary unions of representatives in the quotient.
-/
namespace InfinitaryCombinatorics.SetIdeal
open Set Filter Cardinal
universe u
variable {X I : Type u} {J : SetIdeal X} {p : I → Set X}
  (hp : ∀ i, Positive J (p i)) (hd : Pairwise (fun i j => Disjoint (p i) (p j)))

include hp hd in
theorem antichainMod_of_disjoint : AntichainMod J p := by
  refine ⟨hp,fun i j h => J.subset_small J.empty_small ?_⟩
  exact fun _ e => disjoint_left.mp (hd h) e.1 e.2

include hp hd in
theorem classOf_union_le_iff (s t : Set I) :
    classOf J (⋃ i ∈ s, p i) ≤ classOf J (⋃ i ∈ t, p i) ↔ s ⊆ t := by
  rw [classOf_le]
  constructor
  · intro h i hi
    by_contra hit
    apply hp i
    refine J.subset_small h (fun x hx => ⟨mem_iUnion₂.mpr ⟨i,hi,hx⟩,?_⟩)
    intro ht
    obtain ⟨j,hj,hm⟩ := mem_iUnion₂.mp ht
    exact disjoint_left.mp (hd (show i ≠ j from fun e => hit (e.symm ▸ hj))) hx hm
  intro sub
  refine J.subset_small J.empty_small ?_
  rintro x ⟨hx,hn⟩
  obtain ⟨i,hi,hm⟩ := mem_iUnion₂.mp hx
  exact hn (mem_iUnion₂.mpr ⟨i,sub hi,hm⟩)

include hp hd in
theorem quotient_lower_of_disjoint : 2 ^ #I ≤ #(Germ (dual J) Prop) := by
  let f (s : Set I) := classOf J (⋃ i ∈ s, p i)
  have inj : Function.Injective f := fun s t e =>
    Subset.antisymm ((classOf_union_le_iff hp hd s t).mp e.le)
      ((classOf_union_le_iff hp hd t s).mp e.ge)
  simpa only [mk_set] using mk_le_of_injective inj

theorem quotient_card_of_disjoint {q : X → Set X} (hq : ∀ i, Positive J (q i))
    (disj : Pairwise (fun i j => Disjoint (q i) (q j))) :
    #(Germ (dual J) Prop) = 2 ^ #X := by
  refine le_antisymm ?_ (quotient_lower_of_disjoint hq disj)
  exact (mk_le_of_surjective (classOf_surjective J)).trans_eq mk_set

end InfinitaryCombinatorics.SetIdeal
