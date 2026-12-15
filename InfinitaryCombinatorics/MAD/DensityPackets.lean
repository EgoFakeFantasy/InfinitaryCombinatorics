import InfinitaryCombinatorics.Filters.Density
import InfinitaryCombinatorics.MAD.PositiveDiagonal

/-!
# Sparse packets of asymptotic density zero

The common thinning device for Brendle–Guzmán–Hrušák–Raghavan,
Corollary 52 and Proposition 53.  A packet need have no prescribed
cardinality. Influence of the first finitely many packets disappears
when the upper-ratio submeasure is restricted to a tail.
-/

namespace InfinitaryCombinatorics.SetIdeal.SparsePackets
open Set Filter Topology
open scoped ENNReal

def Spaced (k : ℕ) (s : Set ℕ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x < y → x+k ≤ y

theorem combine {k : ℕ} {s t : Set ℕ} (l : Spaced k s) (r : Spaced k t)
    (sep : ∀ x ∈ s, ∀ y ∈ t, x+k ≤ y) : Spaced k (s ∪ t) := by
  rintro x (hx|hx) y (hy|hy) h
  · exact l x hx y hy h
  · exact sep x hx y hy
  · exact (not_lt.mpr (le_trans (Nat.le_add_right _ _) (sep y hy x hx)) h).elim
  exact r x hx y hy h

theorem count_prefix {k : ℕ} {s : Set ℕ} (h : Spaced k s) (above : ∀ i ∈ s, k ≤ i)
    (n : ℕ) : prefixCount s n * k ≤ n := by
  let T := prefixSet s n ×ˢ Finset.range k
  let f := fun z : ℕ × ℕ => z.1 - z.2
  have range : ∀ z ∈ T, f z ∈ Finset.range n := by
    intro z hz
    exact Finset.mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _)
      (mem_prefixSet.mp (Finset.mem_product.mp hz).1).1)
  have inj : Set.InjOn f (↑T : Set (ℕ × ℕ)) := by
    rintro ⟨x,i⟩ a ⟨y,j⟩ b e
    obtain ⟨hx,hi⟩ := Finset.mem_product.mp a
    obtain ⟨hy,hj⟩ := Finset.mem_product.mp b
    have m : x ∈ s := (mem_prefixSet.mp hx).2
    have l : y ∈ s := (mem_prefixSet.mp hy).2
    have hxk := above x m
    have hyk := above y l
    have i' : i < k := Finset.mem_range.mp hi
    have j' : j < k := Finset.mem_range.mp hj
    change x-i = y-j at e
    have a' := h x m y l
    have b' := h y l x m
    exact Prod.ext (by dsimp;omega) (by dsimp;omega)
  simpa only [T,prefixCount,Finset.card_product,Finset.card_range] using
    (Finset.card_le_card_of_injOn f range inj)

theorem upper {k : ℕ} {s : Set ℕ} (h : Spaced k s) (above : ∀ i ∈ s, k ≤ i) :
    upperRatio s ≤ (k : ℝ≥0∞)⁻¹ := by
  refine iSup_le fun n => ENNReal.le_inv_iff_mul_le.mpr ?_
  rw [ratio,mul_right_comm]
  exact (mul_le_mul' (show (prefixCount s n : ℝ≥0∞) * k ≤ n by
    exact_mod_cast count_prefix h above n) (le_refl (n : ℝ≥0∞)⁻¹)).trans (ENNReal.mul_inv_le_one _)

/-- The spacing test need hold only on a suitable tail for each k. -/
theorem zero {s : Set ℕ} (h : ∀ k, ∃ m : ℕ, k ≤ m ∧ Spaced k (s \ Iio m)) :
    densityZero.Small (· ∈ s) := by
  intro ε pos
  obtain ⟨k,l⟩ := eventually_atTop.mp
    ((tendsto_order.mp ENNReal.tendsto_inv_nat_nhds_zero).2 _ pos)
  obtain ⟨m,le,t⟩ := h k
  exact ⟨m,(upper t fun i e => le.trans (le_of_not_gt e.2)).trans (l k le_rfl).le⟩

/-- Every packet is picked beyond all earlier packets. The caller
may prescribe a different side condition at every stage. -/
theorem diagonal (Good : ℕ → Set ℕ → Prop)
    (step : ∀ k : ℕ, 0 < k → ∀ m : ℕ, ∃ s : Set ℕ, s.Finite ∧ Spaced k s ∧
      (∀ x ∈ s, m ≤ x) ∧ Good k s) :
    ∃ s : ℕ → Set ℕ, (∀ n, (s n).Finite ∧ Good (n+1) (s n)) ∧
      densityZero.Small (· ∈ (⋃ n, s n)) := by
  choose p fin space above ok using fun (n m : ℕ) => step _ n.succ_pos m
  choose b bound using fun (n m : ℕ) => (fin n m).bddAbove
  let a := Nat.rec (motive := fun _ => ℕ) 0 (fun n m => max m (b n m) + (n+1))
  let s := fun i => p i (a i)
  have inc : StrictMono a := strictMono_nat_of_lt_succ fun i =>
    lt_of_le_of_lt (le_max_left (a i) (b i (a i))) (Nat.lt_add_of_pos_right i.succ_pos)
  have sep {i j} (l : i < j) {x y} (hx : x ∈ s i) (hy : y ∈ s j) :
      x+(i+1) ≤ y :=
    le_trans (Nat.add_le_add_right ((bound i (a i) hx).trans (le_max_right _ _)) (i+1))
      ((inc.monotone l).trans (above j _ _ hy))
  refine ⟨s,fun n => ⟨fin n _,ok n _⟩,zero fun k => ?_⟩
  have tmp : (⋃ i ∈ Iio k, s i).Finite :=
    (finite_lt_nat k).biUnion fun i _ => fin i _
  obtain ⟨M,big⟩ := tmp.bddAbove
  have tail {n} (h : n ∈ (⋃ i, s i) \ Iio (max k (M+1))) : ∃ i ≥ k, n ∈ s i := by
    obtain ⟨i,l⟩ := mem_iUnion.mp h.1
    have u : max k (M+1) ≤ n := le_of_not_gt h.2
    exact ⟨i,le_of_not_gt (fun m => (Nat.not_succ_le_self M) (((le_max_right _ _).trans u).trans
      (big (mem_iUnion₂.mpr ⟨i,m,l⟩)))),l⟩
  refine ⟨_,le_max_left k (M+1),?_⟩
  intro x hx y hy l
  obtain ⟨i,ki,xi⟩ := tail hx
  obtain ⟨j,_,yj⟩ := tail hy
  apply le_trans (Nat.add_le_add_left (ki.trans (Nat.le_succ _)) x)
  rcases lt_trichotomy i j with d|rfl|d
  · exact sep d xi yj
  · exact space i (a i) _ xi _ yj l
  exact (not_lt.mpr ((Nat.le_add_right _ _).trans (sep d yj xi)) l).elim

/-- The ordinary finite decomposition of ℕ into k arithmetic rows. -/
theorem rows {k : ℕ} (pos : 0 < k) :
    ∃ P : Fin k → Set ℕ, (∀ i, Spaced k (P i)) ∧ (⋃ i, P i) = univ := by
  let P (i : Fin k) := Set.range fun n : ℕ => i.val + k*n
  refine ⟨P,?_,eq_univ_of_forall fun x => mem_iUnion.mpr
    ⟨⟨x % k,Nat.mod_lt _ pos⟩,x/k,Nat.mod_add_div x k⟩⟩
  rintro i _ ⟨n,rfl⟩ _ ⟨m,rfl⟩ h
  have nm : n < m := lt_of_not_ge fun e =>
    h.not_ge (Nat.add_le_add_left (Nat.mul_le_mul_left _ e) _)
  have t := Nat.mul_le_mul_left k nm
  rw [Nat.mul_succ] at t
  exact le_trans (Nat.add_assoc _ _ _).le (Nat.add_le_add_left t _)

end InfinitaryCombinatorics.SetIdeal.SparsePackets
