import InfinitaryCombinatorics.MAD.Silver
import InfinitaryCombinatorics.Invariants.Groupwise

/-!
# The adjacent-pair code for the distributivity bound on analytic MAD covers

Castro and Guzmán, *How many analytic sets are needed to form a MAD family?*,
Definition 10 and Lemma 14. We need no partition: an edge e(i,j) may be any
element of row i above j. The rows themselves need not be disjoint.
-/

namespace InfinitaryCombinatorics.MADTheory.Neighbour
open Set MeasureTheory TopologicalSpace

variable {e : ℕ → ℕ → ℕ} {x y : Set ℕ} {i j k : ℕ}

/-- Consecutive entries of an increasing enumeration, without choosing the enumeration. -/
def Next (x : Set ℕ) (i j : ℕ) : Prop :=
  i ∈ x ∧ j ∈ x ∧ i < j ∧ ∀ k, i < k → k < j → k ∉ x

def hat (e : ℕ → ℕ → ℕ) (x : Set ℕ) : Set ℕ :=
  {n | ∃ i j, Next x i j ∧ n = e i j}

theorem Next.unique (h : Next x i j) (h' : Next x i k) : j = k :=
  le_antisymm (le_of_not_gt fun he => h.2.2.2 k h'.2.2.1 he h'.2.1)
    (le_of_not_gt fun he => h'.2.2.2 j h.2.2.1 he h.2.1)

theorem next_exists (hx : x.Infinite) (hi : i ∈ x) : ∃ j, Next x i j := by
  let T := {j ∈ x | i < j}
  have ht : T.Nonempty := hx.exists_gt i
  have hm := Nat.sInf_mem ht
  exact ⟨sInf T,hi,hm.1,hm.2,fun _ hk hlt h =>
    (Nat.sInf_le (show _ ∈ T from ⟨h,hk⟩)).not_gt hlt⟩

theorem hat_infinite (he : ∀ i j, j < e i j) (hx : x.Infinite) : (hat e x).Infinite := by
  apply infinite_of_forall_exists_gt
  intro k
  obtain ⟨i,hi,hi'⟩ := hx.exists_gt k
  obtain ⟨j,hj⟩ := next_exists hx hi
  exact ⟨_,⟨i,j,hj,rfl⟩,lt_trans hi' (lt_trans hj.2.2.1 (he i j))⟩

/-- Changing finitely many entries can only affect finitely many starting rows.
Mere inclusion would not preserve adjacency. -/
theorem hat_almost (h : AlmostSubset x y) (h' : AlmostSubset y x) :
    AlmostSubset (hat e x) (hat e y) := by
  obtain ⟨m,hm⟩ := almostSubset_iff_eventually.mp h
  obtain ⟨n,hn⟩ := almostSubset_iff_eventually.mp h'
  let R (i) := {z | ∃ j, Next x i j ∧ z = e i j}
  have hf (i) : (R i).Finite := by
    apply Subsingleton.finite
    rintro _ ⟨j,hj,rfl⟩ _ ⟨k,hk,rfl⟩
    rw [hj.unique hk]
  apply ((finite_Iic (max m n)).biUnion fun i _ => hf i).subset
  rintro z ⟨⟨i,j,hij,rfl⟩,hx⟩
  refine mem_iUnion₂.mpr ⟨i,?_,j,hij,rfl⟩
  by_contra hi
  have ht : max m n < i := lt_of_not_ge hi
  have hmi := (le_max_left m n).trans ht.le
  have hni := (le_max_right m n).trans ht.le
  exact hx ⟨i,j,⟨hm i hmi hij.1,hm j (hmi.trans hij.2.2.1.le) hij.2.1,hij.2.2.1,
    fun k hik hkj hy => hij.2.2.2 k hik hkj (hn k (hni.trans hik.le) hy)⟩,rfl⟩

theorem hit_transfer {a : Set ℕ} (h : AlmostSubset x y) (h' : AlmostSubset y x)
    (hx : (hat e x ∩ a).Infinite) : (hat e y ∩ a).Infinite := by
  apply (hx.diff (hat_almost (e := e) h h')).mono
  exact fun _ hi => ⟨Classical.byContradiction fun hn => hi.2 ⟨hi.1.1,hn⟩,hi.1.2⟩

/-- A useful preliminary Ramsey dichotomy: one side takes all ordered pairs. -/
theorem edge_decision (e : ℕ → ℕ → ℕ) (hx : x.Infinite) (a : Set ℕ) :
    ∃ y ⊆ x, y.Infinite ∧
      ((∀ i ∈ y, ∀ j ∈ y, i < j → e i j ∈ a) ∨ (∀ i ∈ y, ∀ j ∈ y, i < j → e i j ∉ a)) := by
  classical
  let c : PairColoring ℕ Bool := ⟨fun i j => decide (e (min i j) (max i j) ∈ a),
    fun i j => by simp only [min_comm i j,max_comm i j]⟩
  obtain ⟨y,hy,hp,k,hk⟩ := SetIdeal.finite_happy.ramsey (x := x) hx c
  have dec (i) (hi : i ∈ y) (j) (hj : j ∈ y) (hij : i < j) :
      decide (e i j ∈ a) = k := by
    simpa [c,min_eq_left hij.le,max_eq_right hij.le] using hk i hi j hj hij.ne
  refine ⟨y,hy,hp,?_⟩
  cases k with
  | true => exact .inl (fun i hi j hj hij => of_decide_eq_true (dec i hi j hj hij))
  | false => exact .inr (fun i hi j hj hij => of_decide_eq_false (dec i hi j hj hij))

variable {X : Type*} [TopologicalSpace X] {f : X → ℕ → Bool} {U : Set X}

def output (f : X → ℕ → Bool) (b : X) : Set ℕ := {i | f b i = true}

def Hit (e : ℕ → ℕ → ℕ) (f : X → ℕ → Bool) (U : Set X) : Set (Set ℕ) :=
  {y | ∃ b ∈ U, (hat e y ∩ output f b).Infinite}

private theorem isOpen_step :
    IsOpen {p : (ℕ → Bool) × X | Next {n | p.1 n = true} i j} := by
  by_cases hij : i < j
  · let A (k : ℕ) : Set ((ℕ → Bool) × X) := {p | p.1 k = true}
    have he : {p : (ℕ → Bool) × X | Next {n | p.1 n = true} i j} =
        A i ∩ A j ∩ ⋂ k ∈ Finset.Ioo i j, (A k)ᶜ := by
      ext p
      simp only [Next,mem_setOf_eq,hij,true_and,mem_inter_iff,A,
        mem_iInter,Finset.mem_Ioo,mem_compl_iff,and_imp,and_assoc]
    have ho (k : ℕ) : IsOpen (A k) :=
      (isOpen_discrete ({true} : Set Bool)).preimage ((continuous_apply k).comp
        (continuous_fst : Continuous (Prod.fst : ((ℕ → Bool) × X) → (ℕ → Bool))))
    rw [he]
    apply ((ho i).inter (ho j)).inter
    exact isOpen_biInter_finset fun k _ =>
      (isOpen_discrete ({true}ᶜ : Set Bool)).preimage ((continuous_apply k).comp
        (continuous_fst : Continuous (Prod.fst : ((ℕ → Bool) × X) → (ℕ → Bool))))
  · have he : {p : (ℕ → Bool) × X | Next {n | p.1 n = true} i j} = ∅ := by
      ext p; simp [Next,hij]
    rw [he]
    exact isOpen_empty

private theorem isOpen_step_above (hf : Continuous f) (e : ℕ → ℕ → ℕ) (k : ℕ) :
    IsOpen {p : (ℕ → Bool) × X | ∃ m ∈ hat e {n | p.1 n = true} ∩ output f p.2, k < m} := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro p ⟨m,⟨⟨i,j,hn,rfl⟩,hm⟩,hkm⟩
  have ho : IsOpen {q : (ℕ → Bool) × X | e i j ∈ output f q.2} :=
    (isOpen_discrete ({true} : Set Bool)).preimage
      (((continuous_apply _).comp hf).comp continuous_snd)
  refine ⟨_,?_,isOpen_step.inter ho,hn,hm⟩
  exact fun q hq => ⟨_,⟨⟨i,j,hq.1,rfl⟩,hq.2⟩,hkm⟩

/-- The test may be restricted to any open subset of the Polish parameter
space. This is the coordinate-free version of the subtree tests in §3. -/
theorem hit_analytic [PolishSpace X] (hf : Continuous f) (hu : IsOpen U) (e : ℕ → ℕ → ℕ) :
    AnalyticSet {w : ℕ → Bool | {i | w i = true} ∈ Hit e f U} := by
  let R (k) := {p : (ℕ → Bool) × X |
    ∃ m ∈ hat e {n | p.1 n = true} ∩ output f p.2, k < m}
  let T := (Prod.snd ⁻¹' U) ∩ ⋂ k, R k
  have he : {w : ℕ → Bool | {i | w i = true} ∈ Hit e f U} = Prod.fst '' T := by
    ext w
    constructor
    · rintro ⟨b,hb,hi⟩
      exact ⟨(w,b),⟨hb,mem_iInter.mpr fun k => hi.exists_gt k⟩,rfl⟩
    · rintro ⟨⟨w,b⟩,⟨hb,hi⟩,rfl⟩
      exact ⟨b,hb,infinite_of_forall_exists_gt (mem_iInter.mp hi)⟩
  rw [he]
  letI : MeasurableSpace X := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  have ht : MeasurableSet T := (hu.preimage continuous_snd).measurableSet.inter
    (MeasurableSet.iInter fun i => (isOpen_step_above hf e i).measurableSet)
  exact ht.analyticSet_image measurable_fst

end InfinitaryCombinatorics.MADTheory.Neighbour
