import Mathlib.Order.Interval.Finset.Nat
import InfinitaryCombinatorics.Invariants.Classical
import InfinitaryCombinatorics.Invariants.Groupwise

/-!
# Tail block-splitting families

Definition 55 of Brendle, Guzmán, Hrušák and Raghavan,
[arXiv:2206.14936, §5.1](https://arxiv.org/pdf/2206.14936#page=18).

The indices are the actual first uncountable ordinal. We use finite
subsets, not a fixed partition of the naturals. Removing the empty
set makes no difference to either of the two infinitude clauses.
-/
namespace InfinitaryCombinatorics.MADTheory.TailBlocks
open Set Cardinal Invariants

abbrev Index := (ℵ₁ : Cardinal.{0}).ord.ToType

def Inside (P : Set (Finset ℕ)) (s : Set ℕ) : Set (Finset ℕ) :=
  {u ∈ P | (u : Set ℕ) ⊆ s}

def Splits (P : Set (Finset ℕ)) (s : Set ℕ) : Prop :=
  (Inside P s).Infinite ∧ (Inside P sᶜ).Infinite

def Tail (S : Index → Set ℕ) : Prop :=
  (∀ i, (S i).Infinite) ∧
  ∀ P : Set (Finset ℕ), P.Infinite → P.PairwiseDisjoint (fun u => (u : Set ℕ)) →
  ∃ i, ∀ j > i, Splits P (S j)

def Late (s : Finset ℕ) (n : ℕ) := s.Nonempty ∧ ∀ k ∈ s, n ≤ k

theorem later {P : Set (Finset ℕ)} (hi : P.Infinite)
    (hd : P.PairwiseDisjoint (fun u => (u : Set ℕ))) (n : ℕ) :
    {s ∈ P | Late s n}.Infinite := by
  induction n with
  | zero =>
    apply (hi.diff (finite_singleton (∅ : Finset ℕ))).mono
    exact fun s h => ⟨h.1,Finset.nonempty_iff_ne_empty.mpr h.2,fun _ _ => Nat.zero_le _⟩
  | succ n ih =>
    have small : {s ∈ P | n ∈ s}.Subsingleton := by
      intro a ha b hb
      exact by_contra fun ne => disjoint_left.mp (hd ha.1 hb.1 ne) ha.2 hb.2
    apply (ih.diff small.finite).mono
    intro s h
    exact ⟨h.1.1,h.1.2.1,fun k hk => lt_of_le_of_ne (h.1.2.2 k hk)
      (fun e => h.2 ⟨h.1.1,e.symm ▸ hk⟩)⟩

theorem disjoint_rows {f : ℕ → ℕ} (hf : StrictMono f) :
    (range fun n => Finset.Ico (f n) (f (n+1))).PairwiseDisjoint
      (fun u => (u : Set ℕ)) := by
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
  refine disjoint_left.mpr (fun k a b => ?_)
  obtain ⟨ia,ai⟩ := Finset.mem_Ico.mp a
  obtain ⟨jb,bj⟩ := Finset.mem_Ico.mp b
  rcases lt_trichotomy i j with h | h | h
  · exact (ai.trans_le (hf.monotone h)).not_ge jb
  · exact ne (by rw [h])
  exact (bj.trans_le (hf.monotone h)).not_ge ia

theorem interval_hits {f : ℕ → ℕ} (hf : StrictMono f)
    (S : Index → Set ℕ) (hs : Tail S) :
    ∃ i, ∀ j > i, ∀ s ∈ ({S j, (S j)ᶜ} : Set (Set ℕ)),
      ∀ n, ∃ k ≥ n, Ico (f k) (f (k+1)) ⊆ s := by
  let t := fun n => Finset.Ico (f n) (f (n+1))
  have inj : Function.Injective t := by
    intro i j eq
    have st (n) : f n ∈ t n := Finset.mem_Ico.mpr ⟨le_rfl,hf (Nat.lt_succ_self n)⟩
    exact hf.injective (le_antisymm (Finset.mem_Ico.mp (eq ▸ st i : f i ∈ t j)).1
      (Finset.mem_Ico.mp (eq.symm ▸ st j : f j ∈ t i)).1).symm
  obtain ⟨i,hi⟩ := hs.2 (range t) (infinite_range_of_injective inj) (disjoint_rows hf)
  refine ⟨i,fun j ji s ds n => ?_⟩
  have inf : (Inside (range t) s).Infinite := by
    simp only [mem_insert_iff,mem_singleton_iff] at ds
    rcases ds with rfl | rfl
    · exact (hi _ ji).1
    exact (hi _ ji).2
  obtain ⟨_,⟨⟨k,rfl⟩,sub⟩,out⟩ := (inf.diff ((finite_lt_nat n).image t)).nonempty
  exact ⟨k,le_of_not_gt fun kn => out (mem_image_of_mem t kn),fun _ h => sub (Finset.mem_Ico.mpr h)⟩

theorem tail_bounds (hd : dominatingNumber = ℵ₁) :
    ∃ g : Index → ℕ → ℕ, ∀ f, ∃ i, ∀ j > i, EventuallyLE f (g j) := by
  obtain ⟨D,hD,hs⟩ := exists_minimum_dominating
  obtain ⟨e⟩ := Cardinal.eq.mp ((mk_ord_toType _).trans (hs.trans hd).symm)
  let d : Index → ℕ → ℕ := fun i => (e i).val
  have c (i : Index) : (Iio i).Countable :=
    le_aleph0_iff_set_countable.mp <| lt_aleph_one_iff.mp <|
      (mk_Iio_lt i (by rw [mk_ord_toType,Ordinal.type_toType])).trans_eq (mk_ord_toType _)
  choose g hg using fun i => countable_functions_bounded ((c i).image d)
  refine ⟨g,fun f => ?_⟩
  obtain ⟨h,m,l⟩ := hD f
  obtain ⟨i,hi⟩ := e.surjective ⟨h,m⟩
  refine ⟨i,fun j ij => l.trans (hg _ _ ⟨i,ij,?_⟩)⟩
  exact congrArg Subtype.val hi

/-- Observation following Definition 55. No CH assumption is needed. -/
theorem exists_tail (hd : dominatingNumber = ℵ₁) : ∃ S, Tail S := by
  obtain ⟨g,hg⟩ := tail_bounds hd
  choose f hf _ hg' using fun i => thin_gaps (infinite_univ : (univ : Set ℕ).Infinite) (g i)
  let even := range (fun n : ℕ => 2*n)
  let S : Index → Set ℕ := fun i => {x | ∃ n ∈ even, x ∈ Ico (f i n) (f i (n+1))}
  have parity (i : Index) (n : ℕ) {x : ℕ} (m : x ∈ Ico (f i n) (f i (n+1))) :
      x ∈ S i ↔ n ∈ even := by
    refine ⟨?_,fun e => ⟨n,e,m⟩⟩
    rintro ⟨k,hk,lo,up⟩
    have a := (hf i).lt_iff_lt.mp (lo.trans_lt m.2)
    have b := (hf i).lt_iff_lt.mp (m.1.trans_lt up)
    rwa [show n = k by omega]
  refine ⟨S,?_,fun P hP pair => ?_⟩
  · intro i fin
    obtain ⟨n,hn⟩ := fin.bddAbove
    let k := 2*(n+1)
    have le : k ≤ n := (hf i).id_le k |>.trans (hn
      ((parity i k ⟨le_rfl,hf i (Nat.lt_succ_self k)⟩).mpr (mem_range_self _)))
    dsimp [k] at le
    omega
  choose a ha using fun n => (later hP pair n).nonempty
  choose b hb using fun n => (a n).finite_toSet.bddAbove
  obtain ⟨i,hi⟩ := hg b
  refine ⟨i,fun j ji => ?_⟩
  obtain ⟨N,hN⟩ := hi j ji
  have sub (n : ℕ) (hn : N ≤ n) : (a (f j n) : Set ℕ) ⊆ Ico (f j n) (f j (n+1)) :=
    fun _ p => ⟨(ha _).2.2 _ p,
      ((hb _ p).trans (hN _ (hn.trans ((hf j).id_le n)))).trans_lt (hg' j n)⟩
  have inf (s : Set ℕ) (hs : ∀ m, ∃ n ≥ m, Ico (f j n) (f j (n+1)) ⊆ s) :
      (Inside P s).Infinite := by
    intro fin
    obtain ⟨l,hl⟩ := (fin.biUnion (fun a _ => a.finite_toSet)).bddAbove
    obtain ⟨n,hn,t⟩ := hs (max N (l+1))
    obtain ⟨m,hm⟩ := (ha (f j n)).2.1
    have small : m ≤ l := hl (mem_iUnion₂.mpr
      ⟨_,⟨(ha _).1,(sub n ((le_max_left _ _).trans hn)).trans t⟩,hm⟩)
    exact Nat.not_succ_le_self _ ((le_max_right _ _).trans
      (hn.trans (((hf j).id_le n).trans (((ha _).2.2 _ hm).trans small))))
  constructor
  · exact inf _ fun m => ⟨2*m,by omega,fun _ p => (parity j _ p).mpr ⟨m,rfl⟩⟩
  refine inf _ fun m => ⟨2*m+1,by omega,fun _ p h => ?_⟩
  obtain ⟨k,e⟩ := (parity j _ p).mp h
  change 2*k = 2*m+1 at e
  omega

end InfinitaryCombinatorics.MADTheory.TailBlocks
