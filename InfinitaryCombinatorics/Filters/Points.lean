import InfinitaryCombinatorics.Filters.Blass
import InfinitaryCombinatorics.Invariants.Groupwise
import InfinitaryCombinatorics.Partitions.Ramsey

/-! P-ideals, P- and Q-filters, and the partition characterization of
selectivity. Filter properties do not impose freeness. The ultrafilter
theorems state the exact additional hypotheses they use. -/
namespace InfinitaryCombinatorics.SetIdeal
open Set Invariants
universe u
variable {X : Type u}

def PIdeal (J : SetIdeal X) :=
  ∀ s : ℕ → Set X, (∀ i, J.Small (· ∈ s i)) → ∃ a : Set X, J.Small (· ∈ a) ∧ ∀ i, AlmostSubset (s i) a

def PFilter (F : Filter X) :=
  ∀ s : ℕ → Set X, (∀ i, s i ∈ F) → ∃ a ∈ F, ∀ i, AlmostSubset a (s i)

theorem pIdeal_iff (J : SetIdeal X) : PIdeal J ↔ PFilter (dual J) := by
  constructor
  · intro h s hs
    obtain ⟨a,ha,he⟩ := h (fun i => (s i)ᶜ) (fun i => hs i)
    refine ⟨aᶜ,by rwa [mem_dual,compl_compl],fun i => ?_⟩
    exact (he i).subset fun _ hx => ⟨hx.2,hx.1⟩
  · intro h s hs
    obtain ⟨a,ha,he⟩ := h (fun i => (s i)ᶜ) (fun i => by
      rw [mem_dual,compl_compl]; exact hs i)
    refine ⟨aᶜ,ha,fun i => ?_⟩
    exact (he i).subset fun _ hx => ⟨not_not.mp hx.2,fun h => h hx.1⟩

def QFilter (F : Filter ℕ) :=
  ∀ f : ℕ → ℕ, FiniteToOne f → ∃ a ∈ F, InjOn f a

def Selective (F : Filter ℕ) := ∀ f : ℕ → ℕ,
  ∃ a ∈ F, (∃ n, ∀ i ∈ a, f i = n) ∨ InjOn f a

def PPoint (J : SetIdeal ℕ) := Admissible J ∧ J.IsUltrafilterDual ∧ PFilter (dual J)
def QPoint (J : SetIdeal ℕ) := Admissible J ∧ J.IsUltrafilterDual ∧ QFilter (dual J)

variable {J : SetIdeal ℕ} {F : Filter ℕ}

theorem Selective.pFilter (h : Selective F) : PFilter F := by
  classical
  intro s hs
  let p (i n : ℕ) := i ∉ s n
  let f (i : ℕ) := if e : ∃ n, p i n then Nat.find e + 1 else 0
  obtain ⟨a,ha,he⟩ := h f
  rcases he with ⟨n,hn⟩|hi
  · cases n with
    | zero =>
      refine ⟨a,ha,fun n => almostSubset_of_subset (fun i hm => ?_)⟩
      by_contra he
      have ex : ∃ n, p i n := ⟨n,he⟩
      simpa [f,ex] using hn i hm
    | succ n =>
      refine ⟨∅,?_,fun _ => almostSubset_of_subset (empty_subset _)⟩
      apply Filter.mem_of_superset (Filter.inter_mem ha (hs n))
      rintro i ⟨hm,hx⟩
      have e := hn i hm
      unfold f at e
      split at e
      · rename_i ex
        have he : Nat.find ex = n := Nat.succ.inj e
        exact (show p i n from he ▸ Nat.find_spec ex) hx
      · contradiction
  · refine ⟨a,ha,fun n => ?_⟩
    apply Set.Finite.of_finite_image (f := f) _ (hi.mono diff_subset)
    apply (finite_le_nat (n+1)).subset
    rintro _ ⟨i,hm,rfl⟩
    have ex : ∃ k, p i k := ⟨n,hm.2⟩
    change f i ≤ n + 1
    rw [show f i = Nat.find ex + 1 by simp [f,ex]]
    exact Nat.succ_le_succ (Nat.find_min' ex hm.2)

theorem Selective.qFilter (h : Selective F) (free : ∀ a ∈ F, Set.Infinite a) :
    QFilter F := by
  intro f hf
  obtain ⟨a,ha,he⟩ := h f
  rcases he with ⟨n,hn⟩|hi
  · exact (free a ha (((finiteToOne_iff f).mp hf n).subset fun i hi => hn i hi)).elim
  · exact ⟨a,ha,hi⟩

theorem selective_of_pq (hu : J.IsUltrafilterDual) (hp : PFilter (dual J))
    (hq : QFilter (dual J)) : Selective (dual J) := by
  classical
  intro f
  by_cases h : ∃ n, f ⁻¹' {n} ∈ dual J
  · obtain ⟨n,hn⟩ := h
    exact ⟨_,hn,Or.inl ⟨n,fun i hi => hi⟩⟩
  have he (n : ℕ) : (f ⁻¹' {n})ᶜ ∈ dual J :=
    (hu.eventually_or_eventually_not (· ∈ (f ⁻¹' {n} : Set ℕ))).resolve_left (fun e => h ⟨n,e⟩)
  obtain ⟨a,ha,hs⟩ := hp _ he
  let g (i : ℕ) := if i ∈ a then f i else i
  have hg : FiniteToOne g := by
    apply (finiteToOne_iff _).mpr
    intro n
    apply ((hs n).union (finite_singleton n)).subset
    intro i hi
    change g i = n at hi
    by_cases hm : i ∈ a
    · rw [show g i = f i from if_pos hm] at hi
      exact Or.inl ⟨hm,fun hn => hn hi⟩
    · rw [show g i = i from if_neg hm] at hi
      exact Or.inr hi
  obtain ⟨b,hb,hi⟩ := hq g hg
  refine ⟨_,Filter.inter_mem ha hb,Or.inr ?_⟩
  intro i e j d k
  exact hi e.2 d.2 (by simpa only [g,if_pos e.1,if_pos d.1] using k)

theorem Admissible.finite_small (h : Admissible J) {a : Set ℕ} (ha : a.Finite) : J.Small (· ∈ a) := by
  induction a, ha using Set.Finite.induction_on with
  | empty => exact J.empty_small
  | @insert i a _ _ ih =>
    rw [← singleton_union]
    exact J.union_small (h.2 i) ih

theorem Admissible.free (h : Admissible J) (a : Set ℕ) (ha : a ∈ dual J) : a.Infinite := by
  intro hf
  apply h.1
  exact J.subset_small (J.union_small (h.finite_small hf) ha) (fun x _ => em (x ∈ a))

theorem selective_iff_points (hu : J.IsUltrafilterDual) (ha : Admissible J) :
    Selective (dual J) ↔ PPoint J ∧ QPoint J :=
  ⟨fun h => ⟨⟨ha,hu,h.pFilter⟩,ha,hu,h.qFilter ha.free⟩,
    fun h => selective_of_pq hu h.1.2.2 h.2.2.2⟩

/-- Select once from paired blocks and once from the shifted pairs.
Then successive selected points skip an entire intervening block. -/
theorem QFilter.sparse (h : QFilter F) (g : ℕ → ℕ) :
    ∃ a ∈ F, ∀ i ∈ a, ∀ j ∈ a, i < j → g i < j := by
  obtain ⟨t,ht,_,hg⟩ := thin_gaps infinite_univ (fun k => (Finset.range (k+1)).sup g)
  have ex (n : ℕ) : ∃ k, n < t k := ⟨n+1,(Nat.lt_succ_self _).trans_le (ht.id_le _)⟩
  let b (n : ℕ) := Nat.find (ex n)
  have hb (n) : n < t (b n) := Nat.find_spec (ex n)
  have fin (e : ℕ) : FiniteToOne (fun i => (b i + e) / 2) := by
    apply (finiteToOne_iff _).mpr
    intro n
    apply (finite_lt_nat (t (2*n+2))).subset
    intro i hi
    change (b i + e) / 2 = n at hi
    exact (hb i).trans_le (ht.monotone (by omega))
  obtain ⟨a,ha,ia⟩ := h _ (fin 0)
  obtain ⟨c,hc,ic⟩ := h _ (fin 1)
  refine ⟨_,Filter.inter_mem ha hc,?_⟩
  rintro i ⟨hi,hi'⟩ j ⟨hj,hj'⟩ hij
  have m : b i ≤ b j := Nat.find_min' (ex i) (hij.trans (hb j))
  have h₀ : (b i + 0) / 2 ≠ (b j + 0) / 2 := fun e => hij.ne (ia hi hj e)
  have h₁ : (b i + 1) / 2 ≠ (b j + 1) / 2 := fun e => hij.ne (ic hi' hj' e)
  have gap : b i + 1 < b j := by omega
  have l : t (b i + 1) ≤ j := le_of_not_gt (Nat.find_min (ex j) gap)
  exact (Finset.le_sup (f := g) (Finset.mem_range.mpr (Nat.lt_succ_of_le (hb i).le))).trans_lt
    ((hg (b i)).trans_le l)

theorem diagonal_of_pq (hp : PFilter F) (hq : QFilter F) (s : ℕ → Set ℕ)
    (hs : ∀ i, s i ∈ F) : ∃ a ∈ F, ∀ i ∈ a, ∀ j ∈ a, i < j → j ∈ s i := by
  obtain ⟨x,hx,he⟩ := hp s hs
  choose g hg using fun i => almostSubset_iff_eventually.mp (he i)
  obtain ⟨a,ha,hl⟩ := hq.sparse g
  exact ⟨_,Filter.inter_mem hx ha,fun i hi j hj h =>
    hg i j (hl i hi.2 j hj.2 h).le hj.1⟩

theorem ramsey_of_pq (hu : J.IsUltrafilterDual) (hp : PFilter (dual J))
    (hq : QFilter (dual J)) {K : Type u} [Finite K] (c : PairColoring ℕ K) :
    ∃ a ∈ dual J, ∃ k, c.Monochromatic a k := by
  choose d hd using fun i => ultra_finite_color hu (c.color i)
  obtain ⟨k,hk⟩ := ultra_finite_color hu d
  obtain ⟨a,ha,he⟩ := diagonal_of_pq hp hq (fun i => {j | c.color i j = d i}) hd
  let s := a ∩ {i | d i = k}
  have h (i) (hi : i ∈ s) (j) (hj : j ∈ s) (hij : i < j) : c.color i j = k :=
    Eq.trans (he i hi.1 j hj.1 hij) hi.2
  refine ⟨s,Filter.inter_mem ha hk,k,fun i hi j hj hn => ?_⟩
  rcases lt_or_gt_of_ne hn with l|l
  · exact h i hi j hj l
  · exact (c.symm i j).trans (h j hj i hi l)

def RamseyFilter (F : Filter ℕ) := ∀ c : PairColoring ℕ Bool,
  ∃ a ∈ F, ∃ k, c.Monochromatic a k

theorem RamseyFilter.selective (h : RamseyFilter F) : Selective F := by
  intro f
  let c : PairColoring ℕ Bool := ⟨fun i j => decide (f i = f j),fun i j => by simp [eq_comm]⟩
  obtain ⟨a,ha,k,hk⟩ := h c
  refine ⟨a,ha,?_⟩
  cases k with
  | false =>
    right
    intro i hi j hj he
    by_contra hn
    have := hk i hi j hj hn
    simp [c,he] at this
  | true =>
    left
    by_cases he : a.Nonempty
    · obtain ⟨i,hi⟩ := he
      refine ⟨f i,fun j hj => ?_⟩
      by_cases e : j = i
      · exact congrArg _ e
      · simpa [c] using hk j hj i hi e
    · exact ⟨0,fun _ hm => (he ⟨_,hm⟩).elim⟩

theorem ramsey_iff_selective (hu : J.IsUltrafilterDual) (ha : Admissible J) :
    RamseyFilter (dual J) ↔ Selective (dual J) :=
  ⟨RamseyFilter.selective,fun h => ramsey_of_pq hu h.pFilter (h.qFilter ha.free)⟩

end InfinitaryCombinatorics.SetIdeal
