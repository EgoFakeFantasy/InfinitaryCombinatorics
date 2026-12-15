import InfinitaryCombinatorics.MAD.WeakSeparation
import InfinitaryCombinatorics.MAD.ShelahSteprans

/-!
# One common orthogonal set for fewer than 𝔭 many block requests

For the ground input of the Fréchet–Knaster iteration theorem we need
a *tail* of members answering each request. Single-use bookkeeping
does not suffice. We use a pseudointersection of finite approximations,
as in the block method of Brendle–Guzmán–Hrušák–Raghavan, Proposition 45.
Every request below asks for the entire block, not a point hitting it.
-/
namespace InfinitaryCombinatorics.MADTheory.MdSeed
open Set Cardinal Invariants SetIdeal
variable {A : Set (Set ℕ)}

def Accepts (x : Set ℕ) (F : Set (Set ℕ)) : Prop :=
  ∀ n : ℕ, ∃ s ∈ F, s ⊆ x ∧ Disjoint s (Iic n)

private theorem choose_block (ha : R0.AlmostDisjoint A) (F : Set (Set ℕ))
    (n : ℕ) {B : Set ℕ} (hb : InIdeal A B) :
    ∃ s : Set ℕ, s.Finite ∧ s.Nonempty ∧ Disjoint s (B ∪ Iic n) ∧
      (FinPositive (generatedIdeal A) F → s ∈ F) := by
  have small := hb.union (inIdeal_of_finite A (finite_Iic n))
  by_cases pos : FinPositive (generatedIdeal A) F
  · obtain ⟨s,hs,avoid⟩ := pos.2 (B ∪ Iic n) small
    exact ⟨s,(pos.1 s hs).1,(pos.1 s hs).2,avoid,fun _ => hs⟩
  obtain ⟨m,_,out⟩ := not_subset.mp (show ¬ Set.univ ⊆ B ∪ Iic n from fun l =>
    ideal_proper_of_infinite_ad ha (small.mono l))
  exact ⟨{m},finite_singleton _,singleton_nonempty _,disjoint_singleton_left.mpr out,
    fun h => (pos h).elim⟩

theorem simultaneous {T : Type} [Nonempty T] (ha : R0.AlmostDisjoint A)
    (sm : #A < pseudoIntersectionNumber) (size : #T < pseudoIntersectionNumber)
    (Y : T → Set (Set ℕ)) :
    ∃ x, x.Infinite ∧ x ∈ Orthogonal A ∧
      ∀ t, FinPositive (generatedIdeal A) (Y t) → Accepts x (Y t) := by
  classical
  let e : ℕ ≃ ℕ × Finset ℕ := Classical.choice inferInstance
  let trial (k : ℕ) : Set ℕ := ↑(e k).2
  let test (i : A × T × ℕ) := {k : ℕ | Disjoint (trial k) i.1.val ∧
    ∃ s ⊆ trial k, s.Nonempty ∧ Disjoint s (Iic i.2.2) ∧
      (FinPositive (generatedIdeal A) (Y i.2.1) → s ∈ Y i.2.1)}
  have cen : R0.Centered (range test) := by
    intro F sub hf _
    rw [← image_univ] at sub
    obtain ⟨U,_,hu,rfl⟩ := hf.exists_subset_finite_image_eq sub
    let B := ⋃ a ∈ (fun i : A × T × ℕ => i.1.val) '' U, a
    have hb : InIdeal A B := by
      refine ⟨_,hu.image (fun i : A × T × ℕ => i.1.val),?_,AlmostSubset.refl _⟩
      exact image_subset_iff.mpr fun i _ => i.1.property
    choose block fin ne avoid hit using fun i : U => choose_block ha (Y i.val.2.1) i.val.2.2 hb
    letI := hu.fintype
    have finite : (⋃ i : U, block i).Finite := finite_iUnion fin
    let D := finite.toFinset
    refine infinite_of_injective_forall_mem (f := fun r : ℕ => e.symm (r,D))
      (fun _ _ h => congrArg Prod.fst (e.symm.injective h)) ?_
    intro r
    apply mem_iInter₂.mpr
    rintro _ ⟨i,hi,rfl⟩
    have eq : trial (e.symm (r,D)) = ⋃ i : U, block i := by simp [trial,D]
    refine ⟨?_,block ⟨i,hi⟩,eq.symm ▸ subset_iUnion block ⟨i,hi⟩,ne _,
      (avoid _).mono_right subset_union_right,hit ⟨i,hi⟩⟩
    rw [eq]
    apply disjoint_left.mpr
    intro m hm ma
    obtain ⟨j,hj⟩ := mem_iUnion.mp hm
    exact disjoint_left.mp (avoid j) hj (Or.inl (mem_iUnion₂.mpr
      ⟨_,mem_image_of_mem _ hi,ma⟩))
  have small : #(range test) < pseudoIntersectionNumber := by
    apply mk_range_le.trans_lt
    simp only [mk_prod,mk_nat,lift_id]
    have u := aleph0_lt_aleph_one.trans_le pseudo_bounds.1
    exact mul_lt_of_lt u.le sm (mul_lt_of_lt u.le size u)
  obtain ⟨p,inf,ps⟩ : ∃ p, PseudoIntersection (range test) p :=
    by_contradiction fun h => small.not_ge (minimumSize_le (P := PseudoWitness) ⟨cen,h⟩)
  let x := ⋃ k ∈ p, trial k
  obtain ⟨a,ha'⟩ := ha.1.nonempty
  have one (t : T) (n : ℕ) : ∃ s ⊆ x, s.Nonempty ∧ Disjoint s (Iic n) ∧
      (FinPositive (generatedIdeal A) (Y t) → s ∈ Y t) := by
    let i : A × T × ℕ := (⟨a,ha'⟩,t,n)
    obtain ⟨k,hk⟩ := (inf.diff (ps _ (mem_range_self i))).nonempty
    have h : k ∈ test i := not_not.mp fun bad => hk.2 ⟨hk.1,bad⟩
    obtain ⟨s,sub,hs⟩ := h.2
    exact ⟨s,sub.trans (subset_iUnion₂_of_subset k hk.1 subset_rfl),hs⟩
  refine ⟨x,?_,?_,fun t h n => ?_⟩
  · intro fin
    obtain ⟨n,h⟩ := fin.bddAbove
    obtain ⟨_,l,⟨m,hm⟩,d,_⟩ := one Classical.ofNonempty n
    exact disjoint_left.mp d hm (h (l hm))
  · intro b hb
    let i : A × T × ℕ := (⟨b,hb⟩,Classical.ofNonempty,0)
    apply ((ps _ (mem_range_self i)).biUnion (t := trial)
      (fun k _ => Finset.finite_toSet _)).subset
    rintro m ⟨hm,mb⟩
    obtain ⟨k,hk,l⟩ := mem_iUnion₂.mp hm
    exact mem_iUnion₂.mpr ⟨k,⟨hk,fun z => disjoint_left.mp z.1 l mb⟩,l⟩
  obtain ⟨s,sub,_,d,hit⟩ := one t n
  exact ⟨s,hit h,sub,d⟩

end InfinitaryCombinatorics.MADTheory.MdSeed
