import InfinitaryCombinatorics.Forcing.MadBoundingCapture
import InfinitaryCombinatorics.Forcing.LocalComparison
import InfinitaryCombinatorics.MAD.EarlyTraces

/-!
# Proper bounding forcing and a non-⁺-Ramsey MAD

Guzmán, *There is a ⁺-Ramsey MAD family*, Proposition 36. We use
the existing properness criterion and Boolean completion. Properness
bounds the number of *local readings* of subset names, not the size
of the completion. The construction also allows a list of tests on
different orders. All tests are applied separately to one old family.
-/
namespace InfinitaryCombinatorics.Forcing.MadBounding
open Set Cardinal MADTheory
open MADTheory.BranchFans (ray ray_infinite seed seed_ad seed_orthogonal not_ramsey_of_small)

variable {B : Type} [CompleteBooleanAlgebra B] {p : B} {v : ℕ → B} {A : Set (Set ℕ)}
  {P : Type} [Preorder P] [Nonempty P]

/-- A task on the family which can be paid at a countable stage. -/
def Feasible (g : Set (Set ℕ) → Prop) : Prop :=
  ∀ A : Set (Set ℕ), R0.AlmostDisjoint A → A.Countable → (∀ a ∈ A, Absorbs a) →
    ∃ b, ADFamily (insert b A) ∧ Absorbs b ∧ ∀ D, insert b A ⊆ D → g D

def Paid (p : B) (v : ℕ → B) (A : Set (Set ℕ)) : Prop :=
  ∃ a ∈ A, p ⊓ meetValue v a ≠ ⊥

theorem feasible (hb : OmegaBounding B) (hp : p ≠ ⊥) (hv : InfiniteName v) :
    Feasible (Paid p v) := by
  intro A ha hc closed
  by_cases h : Paid p v A
  · obtain ⟨a,hm,hit⟩ := h
    exact ⟨a,by rw [insert_eq_of_mem hm]; exact ha.2,
      closed a hm,fun _ h => ⟨a,h (mem_insert _ _),hit⟩⟩
  have miss (a : Set ℕ) (hm : a ∈ A) : p ≤ finiteOn v a := by
    rw [finiteOn_eq]
    exact le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr
      (Classical.byContradiction fun nz => h ⟨a,hm,nz⟩))
  obtain ⟨a,ho,hc',hit⟩ := extend hb hp hc ha.1.nonempty closed
    (le_top.trans_eq (infiniteValue_iff.mpr hv).symm) miss
  have hi : a.Infinite := fun fin => hit (by rw [meetValue_finite fin,inf_bot_eq])
  exact ⟨a,ad_insert_orthogonal ha.2 hi ho,hc',fun _ h => ⟨a,h (mem_insert _ _),hit⟩⟩

/-- The actual full-name test from the library. -/
def Survives (B : Type) [CompleteBooleanAlgebra B] (A : Set (Set ℕ)) : Prop :=
  ∀ v : ℕ → B, InfiniteName v → (⨅ a : A, finiteOn v a.val) = ⊥

/-- Local readings transfer a witness on an arbitrary Boolean piece.
No equality away from the piece is used. -/
theorem incompatible_paid {x y : ℕ → B}
    (e : ∀ n, AgreeOn p (x n) (y n)) (h : Paid p y A)
    (miss : p ≤ ⨅ a : A, finiteOn x a.val) : False := by
  obtain ⟨a,ha,hit⟩ := h
  have covered : p ≤ finiteOn x a := miss.trans (iInf_le (fun b : A => finiteOn x b.val) ⟨a,ha⟩)
  have same : AgreeOn p (finiteOn x a) (finiteOn y a) :=
    AgreeOn.join fun _ => AgreeOn.meet fun n => AgreeOn.meet fun _ =>
      AgreeOn.meet fun _ => (e n).compl
  have keep : p ≤ finiteOn y a :=
    (inf_eq_left.mpr covered).ge.trans (same.le.trans inf_le_right)
  rw [finiteOn_eq] at keep
  exact hit (disjoint_iff.mp (le_compl_iff_disjoint_right.mp keep))

set_option maxHeartbeats 600000 in
theorem requests (proper : ProperOnClub P) (size : #P ≤ 𝔠)
    (hb : OmegaBounding (Completion P)) :
    ∃ D : Set (Set (Set ℕ) → Prop), D.Nonempty ∧ #D ≤ 𝔠 ∧ (∀ g ∈ D, Feasible g) ∧
      ∀ A, (∀ g ∈ D, g A) → Survives (Completion P) A := by
  let r := (Classical.arbitrary P)
  have htop : InfiniteName (⊤ : ℕ → Completion P) :=
    fun k => top_unique (le_iSup_of_le k (le_iSup_of_le le_rfl le_rfl))
  obtain ⟨F,small,good,read⟩ := proper.localCover size
    (fun x : ℕ → Completion P => x) InfiniteName
  obtain ⟨_,_,w,hw,_⟩ := read _ htop r
  let t := fun h : P × F => Paid (cone h.1) h.2.val
  refine ⟨range t,⟨_,mem_range_self (⟨r,w,hw⟩ : P × F)⟩,mk_range_le.trans ?_,?_,?_⟩
  · simp only [mk_prod,lift_id]
    exact (mul_le_mul' size small).trans_eq (mul_eq_self aleph0_le_continuum)
  · rintro _ ⟨h,rfl⟩
    exact feasible hb (cone_pos _) (good _ h.2.property)
  intro A all x hx
  by_contra miss
  obtain ⟨_,⟨k,rfl⟩,l⟩ := cone_dense.2 _ miss
  obtain ⟨q,le,y,hy,eq⟩ := read x hx k
  exact incompatible_paid (x := x) (y := y) (p := cone q)
    (fun n => eq n) (all _ (mem_range_self (⟨q,y,hy⟩ : P × F)))
    ((cone_mono le).trans l)

theorem Survives.mad [Nontrivial B] (h : Survives B A) (ha : R0.AlmostDisjoint A) :
    MAD A := by
  refine ⟨ha,fun s hs => ?_⟩
  by_contra! no
  have e := h _ ((infinite_check (B := B)).mpr hs)
  have eq (a : A) : finiteOn (checkSubset B s) a.val = ⊤ := by
    have int : meetValue (checkSubset B s) a.val = ⊥ := by
      have hsub : checkSubset B s ⊓ checkSubset B a.val = checkSubset B (s ∩ a.val) := by
        funext n
        by_cases h : n ∈ s <;> by_cases m : n ∈ a.val <;> simp [checkSubset,h,m]
      have inf : (s ∩ a.val).Finite := by simpa [inter_comm] using no a.val a.property
      rw [meetValue,hsub]
      simpa only [meetValue,top_inf_eq] using meetValue_finite (v := (⊤ : ℕ → B)) inf
    rw [finiteOn_eq,int,compl_bot]
  simp only [eq,iInf_top] at e
  exact top_ne_bot e

theorem run (ch : (𝔠 : Cardinal.{0}) = ℵ₁) {D : Set (Set (Set ℕ) → Prop)}
    (ne : D.Nonempty) (size : #D ≤ 𝔠) (tasks : ∀ g ∈ D, Feasible g) :
    ∃ A, seed ⊆ A ∧ R0.AlmostDisjoint A ∧ (∀ a ∈ A, Absorbs a) ∧
      (∀ g ∈ D, g A) := by
  let R (a _ : Set ℕ) := Absorbs a
  have closed {A : Set (Set ℕ)} (hi : A.Infinite) (hr : A.Pairwise R) :
      ∀ a ∈ A, Absorbs a := by
    intro a ha
    obtain ⟨b,hb,ne⟩ := hi.exists_notMem_finite (finite_singleton a)
    exact hr ha hb (fun e => ne e.symm)
  have sm : #seed < 𝔠 :=
    (le_aleph0_iff_set_countable.mpr (countable_range _)).trans_lt aleph0_lt_continuum
  letI : Nonempty D := ne.to_subtype
  have st (t : D) (A : Set (Set ℕ)) (ha : R0.AlmostDisjoint A)
      (pair : A.Pairwise R) (lt : #A < 𝔠) :
      ∃ b, (ADFamily (insert b A) ∧ (insert b A).Pairwise R) ∧
        ∀ E, insert b A ⊆ E → t.val E := by
    have cl := closed ha.1 pair
    obtain ⟨b,ad,hb,ok⟩ := tasks _ t.property _ ha
      (le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp (lt.trans_eq ch))) cl
    refine ⟨b,⟨ad,?_⟩,ok⟩
    intro a hm _ _ _
    rcases mem_insert_iff.mp hm with rfl|h
    · exact hb
    exact cl _ h
  obtain ⟨A,sub,hA,hr,h⟩ := run_ad_pair size (fun t : D => t.val) seed_ad sm R
    (fun _ h _ _ _ => Absorbs.off (seed_orthogonal h)) st
  exact ⟨A,sub,hA,closed hA.1 hr,fun g hg => h ⟨g,hg⟩⟩

theorem failure (ha : MAD A) (sub : seed ⊆ A) (closed : ∀ a ∈ A, Absorbs a) :
    ¬ PlusRamsey A := by
  refine not_ramsey_of_small ha.1.2 sub (fun x => ?_)
  obtain ⟨a,hm,hit⟩ := ha.2 _ (ray_infinite x)
  exact (inIdeal_of_mem hm).mono (closed _ hm x (by simpa [inter_comm] using hit))

/-- One MAD, with each order tested separately. No iteration or product. -/
theorem simultaneous_ch (ch : (𝔠 : Cardinal.{0}) = ℵ₁)
    {I : Type} [Nonempty I] (small : #I ≤ 𝔠)
    (Q : I → Type) [∀ i, Preorder (Q i)] [∀ i, Nonempty (Q i)]
    (proper : ∀ i, ProperOnClub (Q i)) (size : ∀ i, #(Q i) ≤ 𝔠)
    (hb : ∀ i, OmegaBounding (Completion (Q i))) :
    ∃ A, MAD A ∧ ¬ PlusRamsey A ∧ ∀ i, Survives (Completion (Q i)) A := by
  choose D ne cnt good ok using fun i => requests (proper i) (size i) (hb i)
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨A,hA,ad,cl,all⟩ := run ch ((ne i).mono (subset_iUnion D i))
    (union_bound aleph0_le_continuum small D cnt)
    (fun _ h => by obtain ⟨j,hj⟩ := mem_iUnion.mp h; exact good j _ hj)
  have survive (j : I) := ok j A (fun _ h => all _ (mem_iUnion.mpr ⟨j,h⟩))
  have mad := (survive i).mad ad
  exact ⟨A,mad,failure mad hA cl,survive⟩

/-- Guzmán's Proposition 36. -/
theorem non_ramsey_ch (ch : (𝔠 : Cardinal.{0}) = ℵ₁)
    (proper : ProperOnClub P) (size : #P ≤ 𝔠) (hb : OmegaBounding (Completion P)) :
    ∃ A, MAD A ∧ ¬ PlusRamsey A ∧ Survives (Completion P) A := by
  obtain ⟨A,ha,neg,h⟩ := simultaneous_ch ch (I := Unit)
    ((mk_le_aleph0_iff.mpr inferInstance).trans aleph0_le_continuum)
    (fun _ => P) (fun _ => proper) (fun _ => size) (fun _ => hb)
  exact ⟨A,ha,neg,h ()⟩

end InfinitaryCombinatorics.Forcing.MadBounding
