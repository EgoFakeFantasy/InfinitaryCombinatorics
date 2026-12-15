import InfinitaryCombinatorics.MAD.NowhereSS
import InfinitaryCombinatorics.Forcing.PMadNames
import InfinitaryCombinatorics.MAD.Bookkeeping

/-!
# Countable stages of a generic MAD inside a tall ideal

BGHR §4.2, before Definition 31.  Use the existing P-MAD order, restricted
to conditions all of whose members belong to J.  The order used here has
**infinitely** many members in each condition.  For every proper tall
ideal containing Fin, even a finite seed can be so extended. The unrestricted
P-MAD result is unchanged.
-/

namespace InfinitaryCombinatorics.Forcing.PMadIn
open Set MADTheory SetIdeal

abbrev Condition (J : SetIdeal ℕ) := {p : PMad.Poset // SmallFamily J p.fam}

variable {J I : SetIdeal ℕ} {p q : Condition J} {A : Set (Set ℕ)}

theorem extends_of_le (h : p ≤ q) : q.val.fam ⊆ p.val.fam := PMad.extend h

/-- Any countable approximation, including ∅, extends to one in the order.
This removes any ambiguity about the convention for countable families. -/
theorem seed (hj : Admissible J) (ht : Tall J)
    (ha : ADFamily A) (hs : SmallFamily J A) (hc : A.Countable) :
    ∃ p : Condition J, A ⊆ p.val.fam := by
  obtain ⟨M,sub,hm,he⟩ := small_mad_extension hj ht ha hs
  let e := hm.1.1.natEmbedding M
  let g (n : ℕ) := (e n).val
  have inj : Function.Injective g := Subtype.val_injective.comp e.injective
  have s : A ∪ range g ⊆ M := union_subset sub (by rintro _ ⟨n,rfl⟩; exact (e n).property)
  have ad : R0.AlmostDisjoint (A ∪ range g) :=
    ⟨(infinite_range_of_injective inj).mono subset_union_right,ADFamily.mono hm.1.2 s⟩
  exact ⟨⟨⟨_,ad,hc.union (countable_range _)⟩,fun _ m => he _ (inIdeal_of_mem (s m))⟩,
    subset_union_left⟩

theorem closed (J : SetIdeal ℕ) : CountablyClosed (Condition J) := by
  intro f hf
  obtain ⟨r,low⟩ := PMad.closed (fun i => (f i).val) (fun _ _ e => hf e)
  let D := ⋃ n, (f n).val.fam
  have s : D ⊆ r.fam := iUnion_subset fun i => PMad.extend (low i)
  have ad : R0.AlmostDisjoint D :=
    ⟨(f 0).val.ad.1.mono (subset_iUnion _ _),ADFamily.mono r.ad.2 s⟩
  have small : SmallFamily J D := by
    intro a m
    obtain ⟨i,h⟩ := mem_iUnion.mp m
    exact (f i).property _ h
  exact ⟨⟨⟨D,ad,countable_iUnion (fun i => (f i).val.count)⟩,small⟩,
    fun n => subset_iUnion (fun i => (f i).val.fam) n⟩

theorem add (p : Condition J) {b : Set ℕ} (hb : J.Small (· ∈ b))
    (inf : b.Infinite) (ho : b ∈ Orthogonal p.val.fam) :
    ∃ q ≤ p, b ∈ q.val.fam := by
  have good : SmallFamily J (insert b p.val.fam) := by
    rintro a (rfl|m)
    · exact hb
    · exact p.property _ m
  let ad := ad_insert_orthogonal p.val.ad.2 inf ho
  exact ⟨⟨PMad.add _ _ ad,good⟩,PMad.add_le _ _ ad,mem_insert _ _⟩

theorem add_small (p : Condition J) {b : Set ℕ} (hb : J.Small (· ∈ b))
    (ho : b ∈ Orthogonal p.val.fam) :
    ∃ q ≤ p, InIdeal q.val.fam b := by
  rcases b.finite_or_infinite with h|h
  · exact ⟨p,le_rfl,inIdeal_of_finite _ h⟩
  obtain ⟨q,l,m⟩ := add p hb h ho
  exact ⟨q,l,inIdeal_of_mem m⟩

theorem dense_hit (ht : Tall J) (p : Condition J) {s : Set ℕ} (hi : s.Infinite) :
    ∃ q ≤ p, ∃ a ∈ q.val.fam, (s ∩ a).Infinite := by
  by_cases h : s ∈ Orthogonal p.val.fam
  · obtain ⟨a,sub,inf,sm⟩ := ht s hi
    obtain ⟨q,l,m⟩ := add p sm inf fun b mb =>
      (h b mb).subset (inter_subset_inter_left _ sub)
    exact ⟨q,l,a,m,inf.mono (subset_inter sub Subset.rfl)⟩
  by_contra no
  exact h fun a m => by_contra fun hit => no ⟨p,le_rfl,a,m,hit⟩

/-- Failure of the map is permanent, even if the condition already
decided it by a finite error or an earlier member. -/
theorem dense_break (hi : Admissible I) (h : AllTracesWeakP I)
    (bad : ¬ Katetov J I) (p : Condition J) (f : ℕ → ℕ) :
    ∃ q ≤ p, ∃ b, InIdeal q.val.fam b ∧ Positive I (f ⁻¹' b) := by
  by_cases hf : KatetovMap (generatedIdeal p.val.fam) I f
  · obtain ⟨b,x,y,z,hit⟩ := h.escape hi p.val.count hf (fun k => bad ⟨f,k⟩)
    obtain ⟨q,l,m⟩ := add p x z y
    exact ⟨q,l,b,inIdeal_of_mem m,hit⟩
  unfold KatetovMap at hf
  push Not at hf
  obtain ⟨b,s,hit⟩ := hf
  exact ⟨p,le_rfl,b,s,hit⟩

end InfinitaryCombinatorics.Forcing.PMadIn
