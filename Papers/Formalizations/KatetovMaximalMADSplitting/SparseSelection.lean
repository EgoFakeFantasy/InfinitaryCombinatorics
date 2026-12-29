import Formalizations.KatetovMaximalMADSplitting.MapClasses
import InfinitaryCombinatorics.MAD.Simultaneous

namespace InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
open Set Cardinal Invariants Invariants.Cichon MADTheory

variable {P : Type} [Monoid P] (M : MapSystem P)

/-- One point from every infinite row, with gaps controlled by an arbitrary function. -/
theorem exists_spaced_selection (D : ℕ → Set ℕ) (hD : ∀ n, (D n).Infinite)
    (a : ℕ → ℕ) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ (∀ n, g n ∈ D n) ∧
      (∀ n, a n < g n) ∧ (∀ n, a (g n) < g (n+1)) := by
  classical
  choose pick hp hlt using fun n k => infinite_exists_gt (hD n) k
  let g : ℕ → ℕ := Nat.rec (pick 0 (a 0))
    (fun n x => pick (n+1) (max x (max (a (n+1)) (a x))))
  have hs (n) : g (n+1) = pick (n+1) (max (g n) (max (a (n+1)) (a (g n)))) := rfl
  refine ⟨g, strictMono_nat_of_lt_succ (fun n => ?_), fun n => ?_,
    fun n => ?_, fun n => ?_⟩
  · rw [hs]
    exact (le_max_left _ _).trans_lt (hlt _ _)
  · cases n with
    | zero => exact hp _ _
    | succ n => rw [hs]; exact hp _ _
  · cases n with
    | zero => exact hlt _ _
    | succ n =>
      rw [hs]
      exact ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (hlt _ _)
  · rw [hs]
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (hlt _ _)

/-- Eventual domination of the representatives suffices: if a preimage of
an earlier point is k, then k is at most that point, because all maps are
increasing. A later value of a second map at k can therefore be excluded
by the gap bound. -/
theorem sparse_diagonal_of_bound (W : Set P) (D : ℕ → Set ℕ)
    (hD : ∀ n, (D n).Infinite) (a : ℕ → ℕ)
    (ha : ∀ w ∈ W, ∃ N, ∀ n ≥ N, M.repr w n ≤ a n) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ (∀ n, g n ∈ D n) ∧
      (∀ w ∈ W, ∃ N, ∀ n ≥ N, M.repr w n < g n) ∧
      (∀ p ∈ W, ∀ q ∈ W, p ≠ q →
        ((M.repr p ⁻¹' range g) ∩ (M.repr q ⁻¹' range g)).Finite) := by
  obtain ⟨g,hg,hmem,hbig,hgap⟩ := exists_spaced_selection D hD a
  refine ⟨g,hg,hmem,fun w hw => ?_,fun p hp q hq hne => ?_⟩
  · obtain ⟨N,hN⟩ := ha w hw
    exact ⟨N,fun n hn => (hN n hn).trans_lt (hbig n)⟩
  · obtain ⟨Np,hNp⟩ := ha p hp
    obtain ⟨Nq,hNq⟩ := ha q hq
    have hsame : {k | M.repr p k = M.repr q k}.Finite :=
      not_infinite.mp (fun hinf => hne (M.agree_inf_eq p q hinf))
    apply ((finite_lt_nat (max Np Nq)).union hsame).subset
    rintro k ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    by_cases hk : k < max Np Nq
    · exact Or.inl hk
    have hnp : Np ≤ k := (le_max_left _ _).trans (Nat.le_of_not_gt hk)
    have hnq : Nq ≤ k := (le_max_right _ _).trans (Nat.le_of_not_gt hk)
    have kip : k ≤ g i := hi ▸ M.ge_id p k
    have kjq : k ≤ g j := hj ▸ M.ge_id q k
    rcases lt_trichotomy i j with hij | hij | hij
    · exfalso
      have hle : g j ≤ a (g i) := by
        calc
          g j = M.repr q k := hj
          _ ≤ M.repr q (g i) := (M.strictMono q).monotone kip
          _ ≤ a (g i) := hNq _ (hnq.trans kip)
      exact (not_le_of_gt ((hgap i).trans_le (hg.monotone (Nat.succ_le_of_lt hij)))) hle
    · exact Or.inr (hi.symm.trans (by simpa only [hij] using hj))
    · exfalso
      have hle : g i ≤ a (g j) := by
        calc
          g i = M.repr p k := hi
          _ ≤ M.repr p (g j) := (M.strictMono p).monotone kjq
          _ ≤ a (g j) := hNp _ (hnp.trans kjq)
      exact (not_le_of_gt ((hgap j).trans_le (hg.monotone (Nat.succ_le_of_lt hij)))) hle

/-- Countable active set, §4 of the manuscript. No positivity oracle is used
in the spacing step; infinitude of the branch conditions is enough. -/
theorem countable_sparse_diagonal (W : Set P) (hW : W.Countable)
    (D : ℕ → Set ℕ) (hD : ∀ n, (D n).Infinite) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ (∀ n, g n ∈ D n) ∧
      (∀ w ∈ W, ∃ N, ∀ n ≥ N, M.repr w n < g n) ∧
      (∀ p ∈ W, ∀ q ∈ W, p ≠ q →
        ((M.repr p ⁻¹' range g) ∩ (M.repr q ⁻¹' range g)).Finite) := by
  obtain ⟨a,ha⟩ := countable_functions_bounded (hW.image M.repr)
  exact sparse_diagonal_of_bound M W D hD a
    (fun w hw => ha _ (mem_image_of_mem _ hw))

/-- The same diagonal works for an arbitrary active set of size less than b. -/
theorem sparse_diagonal_lt_b (W : Set P) (hW : #W < boundingNumber)
    (D : ℕ → Set ℕ) (hD : ∀ n, (D n).Infinite) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ (∀ n, g n ∈ D n) ∧
      (∀ w ∈ W, ∃ N, ∀ n ≥ N, M.repr w n < g n) ∧
      (∀ p ∈ W, ∀ q ∈ W, p ≠ q →
        ((M.repr p ⁻¹' range g) ∩ (M.repr q ⁻¹' range g)).Finite) := by
  obtain ⟨a,ha⟩ := bound_family hW (fun w : W => M.repr w.val)
  exact sparse_diagonal_of_bound M W D hD a (fun w hw => ha ⟨w,hw⟩)


/-- Row selection is scheduled by all pairs of natural numbers, so every
original row is visited infinitely often. The same cross-point avoidance
holds on the entire union of selected points, not merely in each row. -/
theorem sparse_rows_of_bound (W : Set P) (Y : ℕ → Set ℕ)
    (hY : ∀ n, (Y n).Infinite) (a : ℕ → ℕ)
    (ha : ∀ w ∈ W, ∃ N, ∀ n ≥ N, M.repr w n ≤ a n) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ range g ⊆ ⋃ i, Y i ∧
      (∀ i, (range g ∩ Y i).Infinite) ∧
      (∀ w ∈ W, ∃ N, ∀ n ≥ N, M.repr w n < g n) ∧
      (∀ p ∈ W, ∀ q ∈ W, p ≠ q →
        ((M.repr p ⁻¹' range g) ∩ (M.repr q ⁻¹' range g)).Finite) := by
  let D (n : ℕ) := Y (Nat.unpair n).1
  obtain ⟨g,hg,hm,hbig,hcross⟩ := sparse_diagonal_of_bound M W D (fun n => hY _) a ha
  refine ⟨g,hg,?_ ,?_,hbig,hcross⟩
  · rintro _ ⟨n,rfl⟩
    exact mem_iUnion.mpr ⟨(Nat.unpair n).1,hm n⟩
  · intro i
    have hinj : Function.Injective (fun j => g (Nat.pair i j)) := by
      intro j k he
      have hp := hg.injective he
      exact congrArg Prod.snd (by simpa only [Nat.unpair_pair] using congrArg Nat.unpair hp)
    apply (infinite_range_of_injective hinj).mono
    rintro _ ⟨j,rfl⟩
    refine ⟨mem_range_self _,?_⟩
    simpa only [D,Nat.unpair_pair] using hm (Nat.pair i j)

/-- Countable simultaneous thinning, §5 of the manuscript. -/
theorem countable_sparse_rows (W : Set P) (hW : W.Countable)
    (Y : ℕ → Set ℕ) (hY : ∀ n, (Y n).Infinite) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ range g ⊆ ⋃ i, Y i ∧
      (∀ i, (range g ∩ Y i).Infinite) ∧
      (∀ w ∈ W, ∃ N, ∀ n ≥ N, M.repr w n < g n) ∧
      (∀ p ∈ W, ∀ q ∈ W, p ≠ q →
        ((M.repr p ⁻¹' range g) ∩ (M.repr q ⁻¹' range g)).Finite) := by
  obtain ⟨a,ha⟩ := countable_functions_bounded (hW.image M.repr)
  exact sparse_rows_of_bound M W Y hY a
    (fun w hw => ha _ (mem_image_of_mem _ hw))

/-- Simultaneous row thinning below the bounding number. -/
theorem sparse_rows_lt_b (W : Set P) (hW : #W < boundingNumber)
    (Y : ℕ → Set ℕ) (hY : ∀ n, (Y n).Infinite) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ range g ⊆ ⋃ i, Y i ∧
      (∀ i, (range g ∩ Y i).Infinite) ∧
      (∀ w ∈ W, ∃ N, ∀ n ≥ N, M.repr w n < g n) ∧
      (∀ p ∈ W, ∀ q ∈ W, p ≠ q →
        ((M.repr p ⁻¹' range g) ∩ (M.repr q ⁻¹' range g)).Finite) := by
  obtain ⟨a,ha⟩ := bound_family hW (fun w : W => M.repr w.val)
  exact sparse_rows_of_bound M W Y hY a (fun w hw => ha ⟨w,hw⟩)


/-- In §D, an eventually imposed decision can have finite errors in each
branch condition. All of the error-bound functions may be dominated together
when the set of decisions has size less than b. The output then respects
each decision modulo finitely many points. -/
theorem sparse_diagonal_decisions_lt_b
    (W : Set P) (hW : #W < boundingNumber)
    (D : ℕ → Set ℕ) (hD : ∀ n, (D n).Infinite)
    (R : Set (Set ℕ)) (hR : #R < boundingNumber)
    (hdec : ∀ U ∈ R, ∃ N, ∀ n ≥ N, (D n \ U).Finite) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ (∀ n, g n ∈ D n) ∧
      (∀ U ∈ R, AlmostSubset (range g) U) ∧
      (∀ w ∈ W, ∃ N, ∀ n ≥ N, M.repr w n < g n) ∧
      (∀ p ∈ W, ∀ q ∈ W, p ≠ q →
        ((M.repr p ⁻¹' range g) ∩ (M.repr q ⁻¹' range g)).Finite) := by
  classical
  let b (U : R) (n : ℕ) : ℕ := if h : (D n \ U.val).Finite then
    Classical.choose h.bddAbove else 0
  have hb (U : R) (n : ℕ) (hf : (D n \ U.val).Finite) :
      ∀ x ∈ D n \ U.val, x ≤ b U n := by
    intro x hx
    unfold b
    rw [dite_eq_left hf]
    exact Classical.choose_spec hf.bddAbove hx
  obtain ⟨c,hc⟩ := bound_family hR b
  -- Impose the common decision bound before the sparse diagonal selection.
  let D' (n : ℕ) := D n ∩ {k | c n < k}
  have hD' (n : ℕ) : (D' n).Infinite := by
    apply ((hD n).sdiff (finite_le_nat (c n))).mono
    intro x hx
    exact ⟨hx.1,Nat.lt_of_not_ge hx.2⟩
  obtain ⟨v,hv,hvD,hvbig,hvcross⟩ :=
    sparse_diagonal_lt_b M W hW D' hD'
  refine ⟨v,hv,fun n => (hvD n).1,fun U hU => ?_,hvbig,hvcross⟩
  obtain ⟨N,hN⟩ := hdec U hU
  obtain ⟨K,hK⟩ := hc ⟨U,hU⟩
  apply ((finite_lt_nat (max N K)).image v).subset
  rintro x ⟨⟨n,rfl⟩,hx⟩
  refine ⟨n,?_,rfl⟩
  by_contra hn
  have hnN : N ≤ n := (le_max_left _ _).trans (Nat.le_of_not_gt hn)
  have hnK : K ≤ n := (le_max_right _ _).trans (Nat.le_of_not_gt hn)
  have hle := (hb ⟨U,hU⟩ n (hN n hnN) (v n) ⟨(hvD n).1,hx⟩).trans (hK n hnK)
  exact (not_le_of_gt (hvD n).2) hle

end InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
