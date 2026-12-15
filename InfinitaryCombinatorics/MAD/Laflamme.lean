import InfinitaryCombinatorics.Filters.Borel
import InfinitaryCombinatorics.MAD.Katetov

/-!
# A tall Fσ obstruction for Laflamme families

O. Guzmán, *There is a ⁺-Ramsey MAD family*, Def. 26(4) and Cor. 27.
The code space is Cantor space, with actual closed slices. We use bounded
occupancy on the overlapping intervals [n,2n], not a Borel upper bound or
merely a tall ideal. All ideals in the obstruction test contain Fin and
omit the whole set.
-/
namespace InfinitaryCombinatorics
open Set

namespace SetIdeal

/-- The explicit closed-cover interface also produced by
`IsSubmeasure.fin_fsigma`. -/
def FSigma (J : SetIdeal ℕ) : Prop :=
  ∃ F : ℕ → Set (ℕ → Bool), (∀ n, IsClosed (F n)) ∧ codes J = ⋃ n, F n

/-- Every doubled interval contains only boundedly many selected points,
with one finite bound for all the intervals. -/
def dyadicWidth : SetIdeal ℕ where
  Small S := ∃ k : ℕ, ∀ n : ℕ, ({i | S i} ∩ Icc n (2 * n)).encard ≤ k
  empty_small := ⟨0,fun _ => by simp⟩
  subset_small := by
    rintro S T ⟨k,hk⟩ ht
    exact ⟨k,fun n => (encard_le_encard (inter_subset_inter
      (show {i | T i} ⊆ {i | S i} from fun i hi => ht i hi) Subset.rfl)).trans (hk n)⟩
  union_small := by
    rintro S T ⟨k,hk⟩ ⟨l,hl⟩
    refine ⟨k+l,fun n => ?_⟩
    change (({i | S i} ∪ {i | T i}) ∩ Icc n (2 * n)).encard ≤ _
    rw [union_inter_distrib_right,Nat.cast_add]
    exact (encard_union_le _ _).trans (add_le_add (hk n) (hl n))

theorem dyadic_admissible : Admissible dyadicWidth := by
  constructor
  · rintro ⟨k,hk⟩
    have e : (Icc k (2 * k)).encard ≤ (k : ENat) := by
      simpa using hk k
    rw [← Finset.coe_Icc,encard_coe_eq_coe_finsetCard,Nat.card_Icc] at e
    exact (show ¬ 2 * k + 1 - k ≤ k by omega) (by exact_mod_cast e)
  · intro i
    refine ⟨1,fun n => ?_⟩
    simpa using encard_le_encard
      (show {i} ∩ Icc n (2 * n) ⊆ ({i} : Set ℕ) from inter_subset_left)

theorem dyadic_tall : Tall dyadicWidth := by
  intro s hs
  choose f hf hg using fun n => hs.exists_gt (2 * n)
  let g : ℕ → ℕ := Nat.rec (f 0) fun _ x => f x
  have grow (n : ℕ) : 2 * g n < g (n+1) := hg (g n)
  have inc : StrictMono g := strictMono_nat_of_lt_succ fun n => by
    have := grow n
    omega
  refine ⟨range g,range_subset_iff.mpr ?_,infinite_range_of_injective inc.injective,
    1,fun n => ?_⟩
  · rintro (_|j)
    · exact hf 0
    · exact hf (g j)
  · rw [Nat.cast_one,encard_le_one_iff]
    rintro _ _ ⟨⟨i,rfl⟩,hi⟩ ⟨⟨j,rfl⟩,hj⟩
    rcases lt_trichotomy i j with h|h|h
    · have ht := (grow i).trans_le (inc.monotone h)
      exact False.elim ((not_lt_of_ge (hj.2.trans (Nat.mul_le_mul_left 2 hi.1))) ht)
    · rw [h]
    · have ht := (grow j).trans_le (inc.monotone h)
      exact False.elim ((not_lt_of_ge (hi.2.trans (Nat.mul_le_mul_left 2 hj.1))) ht)

theorem dyadic_fsigma : FSigma dyadicWidth := by
  let C (k n : ℕ) := {x : ℕ → Bool | ({i | x i = true} ∩ Icc n (2 * n)).encard ≤ k}
  refine ⟨fun k => ⋂ n, C k n,fun k => isClosed_iInter fun n => ?_,?_⟩
  · apply isOpen_compl_iff.mp
    refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
    let t := {i | x i = true} ∩ Icc n (2 * n)
    have ht : t.Finite := (finite_Icc _ _).subset inter_subset_right
    let U (i : ℕ) := {y : ℕ → Bool | y i = true}
    have ho (i) : IsOpen (U i) :=
      (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply (A := fun _ : ℕ => Bool) i)
    refine ⟨⋂ i ∈ ht.toFinset, U i,?_,isOpen_biInter_finset (fun i _ => ho i),?_⟩
    · intro y hy hle
      apply hx
      refine (encard_le_encard (show t ⊆ {i | y i = true} ∩ Icc n (2*n) from ?_)).trans hle
      intro i hi
      exact ⟨mem_iInter₂.mp hy i (ht.mem_toFinset.mpr hi),hi.2⟩
    · exact mem_iInter₂.mpr fun i hi => (ht.mem_toFinset.mp hi).1
  · ext x
    simp only [mem_iUnion,mem_iInter]
    rfl

end SetIdeal

namespace MADTheory
open SetIdeal

/-- Def. 26(4). The predicate also makes sense before imposing MAD. -/
def Laflamme (A : Set (Set ℕ)) : Prop :=
  ¬ ∃ J : SetIdeal ℕ, Admissible J ∧ FSigma J ∧
    ∀ s : Set ℕ, InIdeal A s → J.Small (· ∈ s)

theorem laflamme_iff {A : Set (Set ℕ)} :
    Laflamme A ↔ ∀ J : SetIdeal ℕ, Admissible J → FSigma J → ¬ SmallFamily J A := by
  constructor
  · intro h J hj hf hs
    exact h ⟨J,hj,hf,generated_below_of_small hj hs⟩
  · rintro h ⟨J,hj,hf,hs⟩
    exact h J hj hf fun _ ha => hs _ (inIdeal_of_mem ha)

theorem not_laflamme_of_width {A : Set (Set ℕ)} (hs : SmallFamily dyadicWidth A) :
    ¬ Laflamme A :=
  fun h => laflamme_iff.mp h _ dyadic_admissible dyadic_fsigma hs

end MADTheory
end InfinitaryCombinatorics
