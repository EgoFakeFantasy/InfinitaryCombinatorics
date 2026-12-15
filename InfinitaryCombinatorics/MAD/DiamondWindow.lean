import InfinitaryCombinatorics.MAD.DiamondPrediction

/-!
# Finite windows for both guessing relations

For a given k, a row must be packed if it can escape the first k
obstacles but not the first k+1. Also pack row k whenever possible.
A locally finite table imposes only finitely many demands per k.
For a constant positive table it is the extra diagonal demand that
allows unbounded rather than dominating guesses.
-/

namespace InfinitaryCombinatorics.MADTheory.Parametrized

open Set SetIdeal Cardinal
open scoped Classical

abbrev Table := ℕ → Set (Finset ℕ)
abbrev History := ℕ → Set ℕ

def ban (u : History) (k : ℕ) : Set ℕ :=
  Iic k ∪ ⋃ j ∈ Iio k, u j

def Window (u : History) (g : Seq) : Set ℕ :=
  {x | ∃ k, x ≤ g k ∧ x ∉ ban u k}

def Free (u : History) (X : Table) (k n : ℕ) (s : Finset ℕ) : Prop :=
  s ∈ X n ∧ ∀ x, x ∉ s ∨ x ∉ ban u k

def Can (u : History) (X : Table) (k n : ℕ) := ∃ s, Free u X k n s

def Need (u : History) (X : Table) (k n : ℕ) :=
  Can u X k n ∧ (n = k ∨ ¬ Can u X (k+1) n)

def Pay (u : History) (X : Table) (k m : ℕ) : Prop :=
  ∀ n, ¬ Need u X k n ∨ ∃ s, Free u X k n s ∧ ∀ x ∈ s, x ≤ m

noncomputable def first (p : ℕ → Prop) : ℕ :=
  if h : ∃ n, p n then Nat.find h else 0

noncomputable def cost (u : History) (X : Table) (k : ℕ) := first (Pay u X k)

variable {u : History} {X : Table} {A : Set (Set ℕ)}

theorem ban_small (h : range u ⊆ A) (k : ℕ) : InIdeal A (ban u k) := by
  apply (inIdeal_of_finite A (finite_Iic k)).union
  refine ⟨u '' Iio k,(finite_Iio k).image u,(image_subset_range _ _).trans h,
    almostSubset_of_subset ?_⟩
  intro x hx
  obtain ⟨j,m,hx'⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨_,mem_image_of_mem u m,hx'⟩

theorem window_orthogonal (g : Seq) : Window u g ∈ Orthogonal (range u) := by
  rintro _ ⟨j,rfl⟩
  apply ((finite_Iic j).biUnion (fun k _ => finite_Iic (g k))).subset
  rintro x ⟨⟨k,l,b⟩,hx⟩
  refine mem_iUnion₂.mpr ⟨k,mem_Iic.mpr (le_of_not_gt fun h => b (Or.inr ?_)),l⟩
  exact mem_iUnion₂.mpr ⟨j,h,hx⟩

theorem can_iff {k n : ℕ} :
    Can u X k n ↔ ∃ s ∈ blockRows X n, Disjoint s (ban u k) := by
  constructor
  · rintro ⟨s,m,h⟩
    exact ⟨_,mem_image_of_mem _ m,disjoint_left.mpr fun x hx => (h x).resolve_left (not_not.mpr hx)⟩
  rintro ⟨_,⟨s,m,rfl⟩,h⟩
  exact ⟨s,m,fun x => or_iff_not_imp_left.mpr fun hx =>
    disjoint_left.mp h (of_not_not hx)⟩

theorem finite_demands (h : range u ⊆ A)
    (good : UniversalGamma (generatedIdeal A) (blockRows X)) (k : ℕ) :
    {n | Need u X k n}.Finite := by
  apply ((good.2 (ban u (k+1)) (ban_small h (k+1))).insert k).subset
  rintro n ⟨_,rfl | bad⟩
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ fun ok => bad (can_iff.mpr ok)

theorem pay_cost (h : range u ⊆ A)
    (good : UniversalGamma (generatedIdeal A) (blockRows X)) (k : ℕ) :
    Pay u X k (cost u X k) := by
  have want : ∃ m, Pay u X k m := by
    let D := {n | Need u X k n}
    have fin : D.Finite := finite_demands h good k
    choose s hs using (show ∀ n : D, ∃ s, Free u X k n.val s from fun n => n.property.1)
    letI : Finite D := fin.to_subtype
    obtain ⟨m,hm⟩ := (finite_iUnion fun n : D => (s n).finite_toSet).bddAbove
    refine ⟨m,fun n => or_iff_not_imp_left.mpr fun need => ?_⟩
    let t : D := ⟨n,of_not_not need⟩
    exact ⟨s t,hs t,fun x hx => hm (mem_iUnion.mpr ⟨t,hx⟩)⟩
  rw [cost,first,dif_pos want]
  exact Nat.find_spec want

theorem pack {k n : ℕ} {g : Seq} (h : range u ⊆ A)
    (good : UniversalGamma (generatedIdeal A) (blockRows X))
    (need : Need u X k n) (enough : cost u X k ≤ g k) :
    ∃ s ∈ blockRows X n, s ⊆ Window u g := by
  obtain ⟨s,⟨m,free⟩,small⟩ := (pay_cost h good k n).resolve_left (not_not.mpr need)
  refine ⟨_,mem_image_of_mem _ m,fun x hx => ⟨k,(small x hx).trans enough,?_⟩⟩
  exact (free x).resolve_left (not_not.mpr hx)

theorem pack_eventually {g : Seq} (h : range u ⊆ A)
    (good : UniversalGamma (generatedIdeal A) (blockRows X))
    (enough : Eventually (cost u X) g) :
    {n | ¬ ∃ s ∈ blockRows X n, s ⊆ Window u g}.Finite := by
  obtain ⟨m,hm⟩ := enough
  apply ((finite_Iio m).union (good.2 (ban u m) (ban_small h m))).subset
  intro n bad
  by_contra outside
  have le : m ≤ n := le_of_not_gt fun lt => outside (Or.inl lt)
  have can : Can u X m n := can_iff.mpr (by_contra fun hn => outside (Or.inr hn))
  let T := {k | k ≤ n ∧ Can u X k n}
  have fin : T.Finite := (finite_Iic n).subset fun _ h' => h'.1
  obtain ⟨k,⟨l,hk⟩,top⟩ := Set.exists_max_image T id fin ⟨m,le,can⟩
  apply bad
  refine pack h good ⟨hk,?_⟩ (hm k (top m ⟨le,can⟩))
  apply or_iff_not_imp_left.mpr
  intro hne
  exact fun hc => Nat.not_succ_le_self k (top (k+1) ⟨lt_of_le_of_ne l (Ne.symm hne),hc⟩)

theorem pack_often {F : Set (Set ℕ)} {g : Seq} (h : range u ⊆ A)
    (same : ∀ n, blockRows X n = F)
    (good : FinPositive (generatedIdeal A) F) (enough : Often (cost u X) g) :
    {s ∈ F | s ⊆ Window u g}.Infinite := by
  have rows : UniversalGamma (generatedIdeal A) (blockRows X) := by
    refine ⟨fun n s hs => (good.1 _ ((same n) ▸ hs)).1,fun b hb => ?_⟩
    apply finite_empty.subset
    intro n bad
    exact (bad ((same n).symm ▸ good.2 b hb)).elim
  intro fin
  obtain ⟨m,hm⟩ := (fin.sUnion fun _ hm => (good.1 _ hm.1).1).bddAbove
  obtain ⟨k,l,hi⟩ := enough m
  have can : Can u X k k := can_iff.mpr (by rw [same]; exact good.2 (ban u k) (ban_small h k))
  obtain ⟨s,⟨mem,free⟩,b⟩ := (pay_cost h rows k k).resolve_left
    (not_not.mpr (show Need u X k k from ⟨can,Or.inl rfl⟩))
  have sf : (s : Set ℕ) ∈ F := (same k) ▸ (show (s : Set ℕ) ∈ blockRows X k from
    mem_image_of_mem _ mem)
  have sub : (s : Set ℕ) ⊆ Window u g :=
    fun x hx => ⟨k,(b x hx).trans hi.le,(free x).resolve_left (not_not.mpr hx)⟩
  obtain ⟨x,hx⟩ := (good.1 _ sf).2
  exact (free x).resolve_left (not_not.mpr hx)
    (Or.inl ((hm (subset_sUnion_of_mem (show (s : Set ℕ) ∈ {s ∈ F | s ⊆ Window u g}
      from ⟨sf,sub⟩) hx)).trans l))

end InfinitaryCombinatorics.MADTheory.Parametrized
