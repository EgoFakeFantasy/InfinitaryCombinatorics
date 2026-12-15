import InfinitaryCombinatorics.MAD.ResidualPackets

/-!
# Defeating a proposed Katětov map

Brendle–Guzmán–Hrušák–Raghavan, arXiv:2206.14936, Lemma 72.
Use the genuine initial-segment density test. A two-colouring splits
every old residual row in half up to rounding. The barrier and the
two colours partition the sample; one colour has at least one third
of its mass. No injectivity or bound on the fibres of f is assumed.
-/

namespace InfinitaryCombinatorics.MADTheory.Residual
open Set SetIdeal BlockDensity

variable {A : Set (Set ℕ)} {X : Set ℕ}

theorem divide (c : Set ℕ) :
    ∃ C : Set ℕ, ∀ s : Set ℕ, s ⊆ C ∨ s ⊆ Cᶜ →
      ∀ i, (rest c i).card / 2 ≤ (rest (c ∪ s) i).card := by
  choose t sub size using fun i =>
    Finset.exists_subset_card_eq (Nat.div_le_self (rest c i).card 2)
  let C := ⋃ i, (t i : Set ℕ)
  refine ⟨C,?_⟩
  intro s e i
  rcases e with e | e
  · have small : rest c i \ t i ⊆ rest (c ∪ s) i := by
      intro x hx
      obtain ⟨u,v⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨a,b⟩ := mem_rest.mp u
      refine mem_rest.mpr ⟨a,not_or.mpr ⟨b,fun m => ?_⟩⟩
      obtain ⟨j,g⟩ := mem_iUnion.mp (e m)
      have eq := row_unique (mem_rest.mp (sub j g)).1 a
      exact v (eq ▸ g)
    have l := Finset.card_le_card small
    rw [Finset.card_sdiff_of_subset (sub _),size] at l
    omega
  rw [← size i]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨u,v⟩ := mem_rest.mp (sub i hx)
  exact mem_rest.mpr ⟨u,not_or.mpr ⟨v,fun k => e k (mem_iUnion.mpr ⟨i,hx⟩)⟩⟩

private theorem thirds (f : ℕ → ℕ) (D C : Set ℕ) {m : ℕ}
    (small : 3 * prefixCount (f ⁻¹' D) m < m) :
    ∃ s : Set ℕ, s.Finite ∧ Disjoint s D ∧ (s ⊆ C ∨ s ⊆ Cᶜ) ∧
      m ≤ 3 * prefixCount (f ⁻¹' s) m := by
  let K := f '' Iio m \ D
  let U := K ∩ C
  let V := K ∩ Cᶜ
  have fin : K.Finite := ((finite_lt_nat m).image f).diff
  have all : Finset.range m ⊆
      prefixSet (f ⁻¹' D) m ∪ (prefixSet (f ⁻¹' U) m ∪ prefixSet (f ⁻¹' V) m) := by
    intro i e
    have l := Finset.mem_range.mp e
    by_cases u : f i ∈ D
    · exact Finset.mem_union_left _ (mem_prefixSet.mpr ⟨l,u⟩)
    have k : f i ∈ K := ⟨⟨i,l,rfl⟩,u⟩
    by_cases a : f i ∈ C
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (mem_prefixSet.mpr ⟨l,k,a⟩))
    exact Finset.mem_union_right _ (Finset.mem_union_right _ (mem_prefixSet.mpr ⟨l,k,a⟩))
  have hi : m ≤ prefixCount (f ⁻¹' D) m +
      (prefixCount (f ⁻¹' U) m + prefixCount (f ⁻¹' V) m) :=
    (Finset.card_range m).symm.le.trans ((Finset.card_le_card all).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add le_rfl (Finset.card_union_le _ _))))
  by_cases l : m ≤ 3 * prefixCount (f ⁻¹' U) m
  · exact ⟨U,fin.subset inter_subset_left,disjoint_left.mpr (fun _ m => m.1.2),
      Or.inl inter_subset_right,l⟩
  exact ⟨V,fin.subset inter_subset_left,disjoint_left.mpr (fun _ m => m.1.2),
    Or.inr inter_subset_right,by omega⟩

/-- The lower bound uses the actual prefix count, not a function counting
the number of distinct values attained by the map. -/
theorem packet_map (h : Stable A) {f : ℕ → ℕ}
    (k : KatetovMap (generatedIdeal A) densityZero f)
    (n r : ℕ) (c : Set ℕ) (m : InIdeal A c) :
    ∃ s, Packet c n r s ∧
      ∃ N > n, N ≤ 3 * prefixCount (f ⁻¹' s) N := by
  let D := barrier c r (2*n+1)
  have tiny := (density_cutoff _).mp (k D (barrier_small h m _ _)) 3
  obtain ⟨M,t⟩ := tiny.bddAbove
  let N := max n M + 1
  have nl : n < N := Nat.lt_succ_of_le (le_max_left _ _)
  have small : 3 * prefixCount (f ⁻¹' D) N < N :=
    lt_of_not_ge fun l => (Nat.lt_succ_of_le (le_max_right n M)).not_ge (t l)
  obtain ⟨C,part⟩ := divide c
  obtain ⟨s,fin,g,side,big⟩ := thirds f D C small
  have live : s.Nonempty := by
    by_contra bad
    have z : prefixSet (f ⁻¹' s) N = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun i a => bad ⟨f i,(mem_prefixSet.mp a).2⟩
    unfold prefixCount at big
    rw [z,Finset.card_empty,mul_zero] at big
    exact (Nat.zero_le n |>.trans_lt nl).not_ge big
  have out (x : ℕ) (e : x ∈ s) : x ∉ D := disjoint_left.mp g e
  refine ⟨s,⟨fin,live,disjoint_left.mpr (fun x a => (outside (out x a)).1),
    fun x a => (outside (out x a)).2.1,?_⟩,N,nl,big⟩
  rintro i ⟨x,a,p⟩
  have l := (outside (out x p)).2.2 i a
  exact lt_of_lt_of_le (by omega) (part s side i)

/-- Lemma 72. The obstruction is witnessed by the newly adjoined set. -/
theorem map_extension (h : Stable A) (hc : A.Countable) (ha : ADFamily A)
    {f : ℕ → ℕ} (k : KatetovMap (generatedIdeal A) densityZero f) :
    ∃ z, z.Infinite ∧ z ∈ Orthogonal A ∧ ADFamily (insert z A) ∧
      Stable (insert z A) ∧ ¬ densityZero.Small (· ∈ (f ⁻¹' z : Set ℕ)) := by
  obtain ⟨z,l,u,t,p,_⟩ := fuse h hc
    (fun n s => ∃ N > n, N ≤ 3 * prefixCount (f ⁻¹' s) N) (packet_map h k)
  refine ⟨z,l,u,ad_insert_orthogonal ha l u,t,fun e => ?_⟩
  obtain ⟨M,g⟩ := ((density_cutoff _).mp e 3).bddAbove
  obtain ⟨s,sz,N,nl,he⟩ := p M
  have count : prefixCount (f ⁻¹' s) N ≤ prefixCount (f ⁻¹' z) N := by
    apply Finset.card_le_card
    intro i m
    obtain ⟨a,b⟩ := mem_prefixSet.mp m
    exact mem_prefixSet.mpr ⟨a,sz b⟩
  exact nl.not_ge (g (he.trans (Nat.mul_le_mul_left _ count)))

end InfinitaryCombinatorics.MADTheory.Residual
