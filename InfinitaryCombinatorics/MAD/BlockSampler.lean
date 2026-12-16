import Mathlib.Data.Finset.Sort
import InfinitaryCombinatorics.MAD.BlockDensityThinning
import InfinitaryCombinatorics.Filters.Blass

/-!
# A finite-to-one sampler for a block-density ideal

For Lemma 70 of Brendle–Guzmán–Hrušák–Raghavan, arXiv:2206.14936,
we give an explicit map instead of invoking the general theorem on
non-pathological P-ideals. Repeat or skip whole rows so that the
length of the next row is no larger than the number of preceding
rows (apart from an initial segment).
-/

namespace InfinitaryCombinatorics.MADTheory.BlockDensity

open Set SetIdeal
noncomputable section

variable (b : ℕ → Finset ℕ)

def pick (i : ℕ) := Nat.findGreatest (fun j => (b j).card ≤ i) i

theorem pick_high (j i : ℕ) (u : j ≤ i) (v : (b j).card ≤ i) : j ≤ pick b i :=
  Nat.le_findGreatest (P := fun j => (b j).card ≤ i) u v

theorem pick_short (i : ℕ) (m : (b 0).card ≤ i) : (b (pick b i)).card ≤ i :=
  Nat.findGreatest_spec (P := fun j => (b j).card ≤ i) (Nat.zero_le _) m

def edge : ℕ → ℕ
  | 0 => 0
  | i+1 => edge i + (b (pick b i)).card

def slot (n : ℕ) := Nat.findGreatest (fun j => edge b j ≤ n) n

def letter (s : Finset ℕ) (k : ℕ) : ℕ :=
  if m : k < s.card then s.orderEmbOfFin rfl ⟨k,m⟩ else 0

def sample (n : ℕ) :=
  letter (b (pick b (slot b n))) (n - edge b (slot b n))

variable {b}

theorem edge_inc (h : Grid b) : StrictMono (edge b) := by
  apply strictMono_nat_of_lt_succ
  intro i
  change edge b i < edge b i + (b (pick b i)).card
  exact Nat.lt_add_of_pos_right (h.pos _)

theorem slot_range (h : Grid b) (n : ℕ) :
    edge b (slot b n) ≤ n ∧ n < edge b (slot b n+1) := by
  refine ⟨Nat.findGreatest_spec (P := fun j => edge b j ≤ n)
    (Nat.zero_le n) (show edge b 0 ≤ n from Nat.zero_le _),?_⟩
  by_contra! e
  exact Nat.not_succ_le_self _ (Nat.le_findGreatest (P := fun j => edge b j ≤ n)
    (((edge_inc h).id_le _).trans e) e)

theorem slot_eq (h : Grid b) {i n : ℕ} (lo : edge b i ≤ n) (hi : n < edge b (i+1)) :
    slot b n = i := by
  obtain ⟨a,c⟩ := slot_range h n
  exact le_antisymm (Nat.le_of_lt_succ ((edge_inc h).lt_iff_lt.mp (a.trans_lt hi)))
    (Nat.le_of_lt_succ ((edge_inc h).lt_iff_lt.mp (lo.trans_lt c)))

theorem sample_eq (h : Grid b) {i n : ℕ} (lo : edge b i ≤ n) (hi : n < edge b (i+1)) :
    sample b n = (b (pick b i)).orderEmbOfFin rfl
      ⟨n - edge b i,by
        change n < edge b i + (b (pick b i)).card at hi
        omega⟩ := by
  have small : n - edge b i < (b (pick b i)).card := by
    change n < edge b i + (b (pick b i)).card at hi
    omega
  unfold sample
  rw [slot_eq h lo hi]
  unfold letter
  exact dif_pos small

theorem sample_mem (h : Grid b) (n : ℕ) :
    sample b n ∈ b (pick b (slot b n)) := by
  obtain ⟨lo,hi⟩ := slot_range h n
  rw [sample_eq h lo hi]
  exact Finset.orderEmbOfFin_mem _ _ _

theorem pick_tail (h : Grid b) (j n : ℕ)
    (m : edge b (max j (b j).card) ≤ n) :
    j ≤ pick b (slot b n) := by
  have l := Nat.le_of_lt_succ ((edge_inc h).lt_iff_lt.mp (m.trans_lt (slot_range h n).2))
  exact pick_high _ _ _ ((max_le_iff.mp l).1) ((max_le_iff.mp l).2)

theorem sample_finiteToOne (h : Grid b) : FiniteToOne (sample b) := by
  intro s hs
  obtain ⟨N,l⟩ := (BlockSeq.touch h hs).bddAbove
  let j := N+1
  apply (finite_lt_nat (edge b (max j (b j).card))).subset
  intro n hn
  change n < edge b (max j (b j).card)
  apply lt_of_not_ge
  intro m
  exact Nat.not_succ_le_self N ((pick_tail h j n m).trans (l ⟨_,sample_mem h n,hn⟩))

private theorem step (h : Grid b) (s : Set ℕ) (i : ℕ) :
    prefixCount (sample b ⁻¹' s) (edge b (i+1)) ≤
      prefixCount (sample b ⁻¹' s) (edge b i) + (keep (b (pick b i)) s).card := by
  classical
  let T := (prefixSet (sample b ⁻¹' s) (edge b (i+1))).filter (edge b i ≤ ·)
  have l (n) (m : n ∈ T) : edge b i ≤ n ∧ n < edge b (i+1) :=
    ⟨(Finset.mem_filter.mp m).2,(mem_prefixSet.mp (Finset.mem_filter.mp m).1).1⟩
  have sub : prefixSet (sample b ⁻¹' s) (edge b (i+1)) ⊆
      prefixSet (sample b ⁻¹' s) (edge b i) ∪ T := by
    intro n m
    rcases lt_or_ge n (edge b i) with lt|le
    · exact Finset.mem_union_left _ (mem_prefixSet.mpr ⟨lt,(mem_prefixSet.mp m).2⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨m,le⟩)
  have inj : InjOn (sample b) (T : Set ℕ) := by
    intro m a n c e
    obtain ⟨u,v⟩ := l m a
    obtain ⟨u',v'⟩ := l n c
    rw [sample_eq h u v,sample_eq h u' v'] at e
    have eq := congrArg Fin.val (((b (pick b i)).orderEmbOfFin rfl).injective e)
    change m - edge b i = n - edge b i at eq
    omega
  have into : T.image (sample b) ⊆ keep (b (pick b i)) s := by
    intro x hx
    obtain ⟨n,m,rfl⟩ := Finset.mem_image.mp hx
    have mem := sample_mem h n
    rw [slot_eq h (l n m).1 (l n m).2] at mem
    exact mem_keep.mpr ⟨mem,(mem_prefixSet.mp (Finset.mem_filter.mp m).1).2⟩
  have short := Finset.card_le_card into
  rw [Finset.card_image_iff.mpr inj] at short
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add le_rfl short))

private theorem prefix_add (h : Grid b) (s : Set ℕ) {D N : ℕ}
    (small : ∀ i ≥ N, D * (keep (b (pick b i)) s).card ≤ (b (pick b i)).card)
    {i : ℕ} (l : N ≤ i) :
    D * prefixCount (sample b ⁻¹' s) (edge b i) ≤
      D * prefixCount (sample b ⁻¹' s) (edge b N) + edge b i := by
  induction i, l using Nat.le_induction with
  | base => exact Nat.le_add_right _ _
  | succ i hi ih =>
    have a := Nat.mul_le_mul_left D (step h s i)
    rw [Nat.mul_add] at a
    have e : edge b (i+1) = edge b i + (b (pick b i)).card := by rw [edge]
    rw [e]
    exact a.trans ((Nat.add_le_add ih (small i hi)).trans_eq (Nat.add_assoc _ _ _))

theorem sample_zero (h : Grid b) {s : Set ℕ} (e : (ideal b h).Small (· ∈ s)) :
    densityZero.Small (· ∈ (sample b ⁻¹' s : Set ℕ)) := by
  apply (density_cutoff _).mpr
  intro d
  let D := 3*d
  obtain ⟨M,t⟩ := (show (heavy b D s).Finite from e D).bddAbove
  let j := M+1
  let N := max (b 0).card (max j (b j).card)
  have small (i : ℕ) (u : N ≤ i) :
      D * (keep (b (pick b i)) s).card ≤ (b (pick b i)).card := by
    have g := max_le_iff.mp (max_le_iff.mp u).2
    have l := pick_high b j i g.1 g.2
    exact le_of_lt (lt_of_not_ge (fun v => Nat.not_succ_le_self M (l.trans (t v))))
  let C := D * prefixCount (sample b ⁻¹' s) (edge b N)
  apply (finite_le_nat (max C (edge b N))).subset
  intro n bad
  change n ≤ max C (edge b N)
  by_contra! z
  have cn := (max_lt_iff.mp z).1
  obtain ⟨lo,hi⟩ := slot_range h n
  have l := Nat.le_of_lt_succ ((edge_inc h).lt_iff_lt.mp ((max_lt_iff.mp z).2.trans hi))
  have size := (pick_short b _ ((le_max_left _ _).trans l)).trans
    (((edge_inc h).id_le _).trans lo)
  have count : prefixCount (sample b ⁻¹' s) n ≤
      prefixCount (sample b ⁻¹' s) (edge b (slot b n+1)) := by
    apply Finset.card_le_card
    intro i m
    obtain ⟨k,v⟩ := mem_prefixSet.mp m
    exact mem_prefixSet.mpr ⟨k.trans hi,v⟩
  have high := (Nat.mul_le_mul_left D count).trans
    (prefix_add h s small (l.trans (Nat.le_succ _)))
  change 3*d * prefixCount (sample b ⁻¹' s) n ≤ C + edge b (slot b n+1) at high
  have edge_eq : edge b (slot b n+1) =
      edge b (slot b n) + (b (pick b (slot b n))).card := by rw [edge]
  rw [edge_eq,Nat.mul_assoc] at high
  have k : n ≤ d * prefixCount (sample b ⁻¹' s) n := bad
  omega

/-- Lemma 70, with a finite-to-one witness. -/
theorem sampler_kb (h : Grid b) : KatetovBlass (ideal b h) densityZero :=
  ⟨sample b,sample_finiteToOne h,fun _ m => sample_zero h m⟩

end
end InfinitaryCombinatorics.MADTheory.BlockDensity
