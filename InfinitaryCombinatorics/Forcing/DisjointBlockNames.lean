import InfinitaryCombinatorics.MAD.TailBlocks
import InfinitaryCombinatorics.Forcing.MadMathiasSplit

/-!
# Names for disjoint families of finite subsets

All predicates are local to a Boolean condition. In particular the
family need not be infinite, or even disjoint, outside that condition.
An empty member is handled by the first finite exception.
-/
namespace InfinitaryCombinatorics.Forcing.MadMathias.Tail
open Set MADTheory.TailBlocks
variable {B : Type} [CompleteBooleanAlgebra B] {X : Finset ℕ → B} {b : B}

/-- There are infinitely many distinct members of X contained in D. -/
def Many (X : Finset ℕ → B) (b : B) (D : Set ℕ) : Prop :=
  ∀ K : Finset (Finset ℕ), b ≤ ⨆ u : {u : Finset ℕ // u ∉ K ∧ (u : Set ℕ) ⊆ D}, X u.val

def Separate (X : Finset ℕ → B) (b : B) : Prop :=
  ∀ s t : Finset ℕ, s ≠ t → ∀ k ∈ s, k ∈ t → b ⊓ X s ⊓ X t = ⊥

/-- Below each nonzero piece one can choose a block avoiding both
any prescribed finite family and all of an initial interval. -/
theorem beyond (inf : Many X b univ) (sep : Separate X b) (n : ℕ)
    {p : B} (pb : p ≤ b) (hp : p ≠ ⊥) (K : Finset (Finset ℕ)) :
    ∃ u ∉ K, Late u n ∧ p ⊓ X u ≠ ⊥ := by
  classical
  induction n generalizing K p with
  | zero =>
    obtain ⟨u,h⟩ := compatible_piece hp (pb.trans (inf (insert ∅ K)))
    obtain ⟨u,⟨out,_⟩⟩ := u
    simp only [Finset.mem_insert,not_or] at out
    exact ⟨u,out.2,⟨Finset.nonempty_iff_ne_empty.mpr out.1,fun _ _ => Nat.zero_le _⟩,h⟩
  | succ n ih =>
    obtain ⟨s,hs,ls,hit⟩ := ih pb hp K
    by_cases sn : n ∈ s
    · obtain ⟨t,ht,lt,ps⟩ := ih (inf_le_left.trans pb) hit (insert s K)
      simp only [Finset.mem_insert,not_or] at ht
      refine ⟨t,ht.2,⟨lt.1,fun i hi => lt_of_le_of_ne (lt.2 _ hi) (fun e => ?_)⟩,
        fun h => ps (bot_unique ((inf_le_inf_right _ inf_le_left).trans_eq h))⟩
      exact ps (bot_unique ((inf_le_inf_right _ (inf_le_inf_right _ pb)).trans_eq
        (sep s t (Ne.symm ht.1) n sn (e.symm ▸ hi))))
    exact ⟨s,hs,⟨ls.1,fun i hi => lt_of_le_of_ne (ls.2 _ hi) (fun e => sn (e.symm ▸ hi))⟩,hit⟩

noncomputable def width (X : Finset ℕ → B) (b : B) (n m : ℕ) : B :=
  (⨆ u : {u : Finset ℕ // Late u n ∧ ∀ k ∈ u, k ≤ m}, X u.val) ⊔ bᶜ

noncomputable def readWidth (X : Finset ℕ → B) (b : B) (n : ℕ) :=
  disjointed (width X b n)

/-- The upper endpoints of late blocks form a total name. The default
outside b does not give any witness on b. -/
theorem width_partition (inf : Many X b univ) (sep : Separate X b) :
    PartitionName (readWidth X b) := by
  constructor
  · intro n
    rw [readWidth,iSup_disjointed]
    apply top_unique
    have cover : b ≤ ⨆ m, width X b n m := by
      rw [← compl_compl (⨆ m, width X b n m),le_compl_iff_disjoint_right]
      apply disjoint_iff.mpr
      by_contra h
      obtain ⟨s,_,hs,hit⟩ := beyond inf sep n inf_le_left h ∅
      obtain ⟨l,hl⟩ := s.finite_toSet.bddAbove
      have le : X s ≤ ⨆ m, width X b n m := by
        apply le_iSup_of_le l
        unfold width
        apply le_sup_of_le_left
        exact le_iSup (fun u : {u : Finset ℕ // Late u n ∧ ∀ k ∈ u, k ≤ l} => X u.val)
          ⟨s,hs,fun _ hk => hl hk⟩
      exact hit (disjoint_iff.mp ((le_compl_iff_disjoint_right.mp inf_le_right).mono_right le))
    exact (sup_compl_eq_top.ge.trans (sup_le cover
      (le_iSup_of_le 0 (show bᶜ ≤ width X b n 0 from le_sup_right))))
  intro n x y ne
  exact (disjoint_disjointed _ ne).eq_bot

theorem possible_width {n m : ℕ} {p : B} (pb : p ≤ b)
    (hit : p ⊓ readWidth X b n m ≠ ⊥) :
    ∃ u, Late u n ∧ (∀ k ∈ u, k ≤ m) ∧ p ⊓ X u ≠ ⊥ := by
  have a : p ⊓ width X b n m ≠ ⊥ :=
    fun e => hit (bot_unique ((inf_le_inf_left _ (disjointed_le _ m)).trans_eq e))
  have off : p ⊓ bᶜ = ⊥ := bot_unique ((inf_le_inf_right _ pb).trans_eq inf_compl_eq_bot)
  unfold width at a
  rw [inf_sup_left,off,sup_bot_eq] at a
  obtain ⟨u,h⟩ := positive_inf_join a
  exact ⟨_,u.property.1,u.property.2,h⟩

end InfinitaryCombinatorics.Forcing.MadMathias.Tail
