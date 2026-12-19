import InfinitaryCombinatorics.Forcing.FrechetKnaster
import InfinitaryCombinatorics.MAD.FamilyIdeal
import InfinitaryCombinatorics.MAD.FinIntersectionLower

/-! The Md system of arXiv:1809.05004, Definition 3.13. The ground
family indexes both the challenges being tested and the finite sets
in the response domain. The eventual threshold precedes the quantifier
over finite sets. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {A : Set (Set ℕ)} {θ : Cardinal.{0}}

def mdTest (A : Set (Set ℕ)) (k : ℕ) (x : Set ℕ) (t : ℕ × Finset A) (b : ℕ) :=
  k ≤ t.1 → ∃ m, t.1 ≤ m ∧ m < b ∧ (∀ a ∈ t.2, m ∉ a.val) ∧ m ∉ x

def StrongMd (θ : Cardinal.{0}) (A : Set (Set ℕ)) :=
  (∀ x ∈ A, x.Infinite) ∧ Strong (TestRelation (mdTest A)) θ (fun a : A => a.val)

theorem mdTest_mono (k : ℕ) (x : Set ℕ) (t : ℕ × Finset A) :
    Monotone (mdTest A k x t) := by
  intro b c l h kn
  obtain ⟨m,lo,hi,out,miss⟩ := h kn
  exact ⟨m,lo,hi.trans_le l,out,miss⟩

/-- Every set positive for the ground ideal has a response which tests
infinite intersection. -/
theorem md_response {y : Set ℕ} (pos : ¬ InIdeal A y) :
    ∃ g, ∀ x : Set ℕ, ¬ TestRelation (mdTest A) x g → (y ∩ x).Infinite := by
  have ex (t : ℕ × Finset A) : ∃ m ∈ y, t.1 ≤ m ∧ ∀ a ∈ t.2, m ∉ a.val := by
    let F := Subtype.val '' (t.2 : Set A)
    have large : (y \ ⋃ a ∈ F, a).Infinite :=
      fun fin => pos ⟨F,t.2.finite_toSet.image _,image_subset_iff.mpr (fun a _ => a.property),fin⟩
    obtain ⟨m,⟨hy,miss⟩,le⟩ := infinite_tail_point large t.1
    exact ⟨m,hy,le,fun a ha h => miss (mem_iUnion₂.mpr ⟨_,mem_image_of_mem _ ha,h⟩)⟩
  choose g hit le out using ex
  -- A single chosen point need not cover the interval. Failure of the
  -- test makes the whole remaining interval a subset of x.
  refine ⟨fun t => g t + 1,fun x hx fin => ?_⟩
  obtain ⟨k,hk⟩ := fin.bddAbove
  apply hx
  refine ⟨k+1,fun t l => ⟨g t,le t,Nat.lt_succ_self _,out t,fun h => ?_⟩⟩
  exact Nat.not_succ_le_self _ ((l.trans (le t)).trans (hk ⟨hit t,h⟩))

theorem StrongMd.mad (strong : StrongMd θ A) (unc : ℵ₀ < θ) (ad : ADFamily A) :
    MAD A := by
  have big := strong.2.1
  refine ⟨⟨infinite_coe_iff.mp (aleph0_le_mk_iff.mp (unc.le.trans big)),ad⟩,fun y hy => ?_⟩
  by_contra none
  have miss : ∀ a ∈ A, ¬ (y ∩ a).Infinite := fun a ha hit => none ⟨a,ha,hit⟩
  have pos : ¬ InIdeal A y := by
    rintro ⟨F,fin,sub,small⟩
    have u := fin.biUnion (fun a ha => show (y ∩ a).Finite from not_infinite.mp (miss a (sub ha)))
    apply hy
    refine (Set.Finite.union small u).subset (fun m hm => ?_)
    by_cases h : m ∈ ⋃ a ∈ F, a
    · obtain ⟨a,ha,ma⟩ := mem_iUnion₂.mp h
      exact Or.inr (mem_iUnion₂.mpr ⟨a,ha,hm,ma⟩)
    exact Or.inl ⟨hm,h⟩
  obtain ⟨g,hg⟩ := md_response pos
  have cover : (univ : Set A) ⊆ {a : A | TestRelation (mdTest A) a.val g} :=
    fun a _ => Classical.byContradiction (fun e => miss _ a.property (hg _ e))
  exact (strong.2.2 g).not_ge (big.trans ((mk_univ (α := A)).ge.trans (mk_le_mk_of_subset cover)))


end InfinitaryCombinatorics.Forcing
