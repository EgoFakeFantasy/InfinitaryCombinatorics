import InfinitaryCombinatorics.MAD.BlockDensity
import InfinitaryCombinatorics.MAD.Katetov
import InfinitaryCombinatorics.MAD.Bookkeeping

/-!
# The dyadic presentation of asymptotic density zero

Brendle–Guzmán–Hrušák–Raghavan, *Combinatorial properties of MAD families*,
arXiv:2206.14936, §5, before Lemma 63. We use [2^i,2^(i+1)), including the
one-point first row. Missing 0 in these rows does not change the ordinary
density-zero ideal. The comparison below quantifies over *all* prefixes.
-/

namespace InfinitaryCombinatorics.MADTheory.Dyadic
open Set SetIdeal BlockDensity

def cell (n : ℕ) := Finset.Ico (2^n) (2^(n+1))

theorem size (n : ℕ) : (cell n).card = 2^n := by
  rw [cell,Nat.card_Ico,pow_succ]
  omega

theorem grow : StrictMono (fun n : ℕ => (2 : ℕ)^n) := by
  apply strictMono_nat_of_lt_succ
  intro n
  change (2 : ℕ)^n < 2^(n+1)
  rw [pow_succ]
  have : 0 < (2 : ℕ)^n := pow_pos (by decide) _
  omega

theorem grid : Grid cell := by
  refine ⟨fun _ => Finset.finite_toSet _,fun n => Finset.card_pos.mp ?_,?_⟩
  · rw [size]
    exact pow_pos (by decide) _
  intro i j h x hx y hy
  exact (Finset.mem_Ico.mp hx).2.trans_le (le_trans
    (show (2:ℕ)^(i+1) ≤ 2^j from grow.monotone h) (Finset.mem_Ico.mp hy).1)

private theorem pmono (a : Set ℕ) {i j : ℕ} (h : i ≤ j) :
    prefixCount a i ≤ prefixCount a j :=
  Finset.card_le_card fun _ m => mem_prefixSet.mpr
    ⟨(mem_prefixSet.mp m).1.trans_le h,(mem_prefixSet.mp m).2⟩

private theorem block_step (a : Set ℕ) (i : ℕ) :
    prefixCount a (2^(i+1)) ≤ prefixCount a (2^i) + (keep (cell i) a).card := by
  apply le_trans _ (Finset.card_union_le _ _)
  refine Finset.card_le_card fun x m => Finset.mem_union.mpr ?_
  obtain ⟨lo,hx⟩ := mem_prefixSet.mp m
  rcases lt_or_ge x (2^i) with ht | ht
  · exact Or.inl (mem_prefixSet.mpr ⟨ht,hx⟩)
  · exact Or.inr (mem_keep.mpr ⟨Finset.mem_Ico.mpr ⟨ht,lo⟩,hx⟩)

theorem cutoff (a : Set ℕ) :
    densityZero.Small (· ∈ a) ↔ ∀ d : ℕ, {n | 2^n ≤ d * (keep (cell n) a).card}.Finite := by
  rw [density_cutoff]
  constructor
  · intro h d
    obtain ⟨N,hN⟩ := (h (2*d)).bddAbove
    apply (finite_le_nat N).subset
    intro n hn
    have p : (keep (cell n) a).card ≤ prefixCount a (2^(n+1)) :=
      Finset.card_le_card fun _ m => mem_prefixSet.mpr
        ⟨(Finset.mem_Ico.mp (mem_keep.mp m).1).2,(mem_keep.mp m).2⟩
    have q := (show 2^n ≤ d * (keep (cell n) a).card from hn).trans
      (Nat.mul_le_mul_left d p)
    apply le_trans (show n ≤ 2^(n+1) from (Nat.le_succ n).trans (grow.id_le _))
    apply hN
    change 2^(n+1) ≤ 2*d * prefixCount a (2^(n+1))
    calc
      _ = 2 * 2^n := pow_succ' _ _
      _ ≤ 2 * (d * prefixCount a (2^(n+1))) := Nat.mul_le_mul_left 2 q
      _ = _ := (Nat.mul_assoc _ _ _).symm
  intro h d
  obtain ⟨N,hN⟩ := (h (4*d)).bddAbove
  let C := (4*d) * prefixCount a (2^(N+1))
  have bound (i : ℕ) : (4*d) * prefixCount a (2^i) ≤ C + 2^i := by
    induction i with
    | zero =>
      exact (Nat.mul_le_mul_left (4*d) (pmono a (grow.monotone (Nat.zero_le _)))).trans
        (Nat.le_add_right C _)
    | succ i ih =>
      by_cases lo : i ≤ N
      · exact (Nat.mul_le_mul_left (4*d) (pmono a (grow.monotone (Nat.succ_le_succ lo)))).trans
          (Nat.le_add_right C _)
      have step := Nat.mul_le_mul_left (4*d) (block_step a i)
      have e : 4*d * (keep (cell i) a).card < 2^i :=
        lt_of_not_ge fun m => lo (hN m)
      rw [Nat.mul_add] at step
      rw [pow_succ]
      rw [pow_succ] at step
      omega
  apply (finite_le_nat C).subset
  intro t ht
  change t ≤ C
  by_cases z : t = 0
  · omega
  have ex : ∃ j, t < (2:ℕ)^j := ⟨t+1,(Nat.lt_succ_self t).trans_le (grow.id_le _)⟩
  let j := Nat.find ex
  have up : t < 2^j := Nat.find_spec ex
  have lo : 2^j ≤ 2*t := by
    cases e : j with
    | zero => simp only [pow_zero]; omega
    | succ i =>
      have v : (2:ℕ)^i ≤ t := le_of_not_gt (Nat.find_min ex
        (show i < j by omega))
      rw [pow_succ]
      omega
  have u := (show t ≤ d * prefixCount a t from ht).trans
    (Nat.mul_le_mul_left d (pmono a up.le))
  have b := bound j
  rw [Nat.mul_assoc] at b
  omega

theorem admissible : Admissible densityZero := by
  refine ⟨densityZero_proper,fun x => (cutoff _).mpr fun d => ?_⟩
  apply (BlockDensity.finite_small grid (finite_singleton x) d).subset
  intro n h
  change (cell n).card ≤ d * (keep (cell n) {x}).card
  rwa [size]

variable {A : Set (Set ℕ)}

theorem old (hs : SmallFamily densityZero A) {C : Set ℕ} (sm : InIdeal A C) :
    densityZero.Small (· ∈ C) :=
  generated_below_of_small admissible hs C sm

/-- One pseudounion for all old members, also controlling finite errors. -/
theorem envelope (hs : SmallFamily densityZero A) (hc : A.Countable) :
    ∃ E, densityZero.Small (· ∈ E) ∧ ∀ a ∈ A, (a \ E).Finite := by
  obtain ⟨B,_,hb,h⟩ := countable_parents hc
  obtain ⟨E,he,inc⟩ := densityZero_pIdeal B fun j => old hs (hb j)
  refine ⟨E,he,fun a ha => ?_⟩
  obtain ⟨i,hi⟩ := h a (inIdeal_of_mem ha)
  exact (show (B i \ E).Finite from inc i).subset fun _ m => ⟨hi m.1,m.2⟩

/-- Reading a piece of a small set in each dyadic row gives an orthogonal
set if the late pieces avoid the envelope. -/
theorem patch {u : ℕ → Finset ℕ} {E : Set ℕ} (sub : ∀ n, u n ⊆ cell n)
    (small : ∀ d : ℕ, {n | 2^n ≤ d * (u n).card}.Finite)
    (inc : ∀ a ∈ A, (a \ E).Finite)
    (bad : {n | ((u n : Set ℕ) ∩ E).Nonempty}.Finite) :
    densityZero.Small (· ∈ (⋃ n, (u n : Set ℕ))) ∧ (⋃ n, (u n : Set ℕ)) ∈ Orthogonal A := by
  constructor
  · apply (cutoff _).mpr
    intro d
    apply (small d).subset
    intro n h
    refine le_trans (show 2^n ≤ d * (keep (cell n) _).card from h)
      (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
    intro x m
    obtain ⟨r,t⟩ := mem_keep.mp m
    obtain ⟨i,w⟩ := mem_iUnion.mp t
    have eq : i = n := BlockSeq.unique grid (sub i w) r
    exact eq ▸ w
  intro a ha
  apply ((inc a ha).union (bad.biUnion (fun n _ => (u n).finite_toSet))).subset
  rintro x ⟨hx,hy⟩
  obtain ⟨n,m⟩ := mem_iUnion.mp hx
  exact or_iff_not_imp_left.mpr fun h =>
    mem_iUnion₂.mpr ⟨n,⟨x,m,by_contra fun ne => h ⟨hy,ne⟩⟩,m⟩

end InfinitaryCombinatorics.MADTheory.Dyadic
