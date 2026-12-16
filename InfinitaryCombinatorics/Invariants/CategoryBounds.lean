import InfinitaryCombinatorics.Invariants.Category

/-! Two reductions for eventual domination, followed by the simultaneous
choice of a real and a function giving the two category equalities. -/
namespace InfinitaryCombinatorics.Invariants.Cichon
open Set Cardinal SetIdeal

theorem bound_family {ι : Type} (hi : #ι < boundingNumber) (f : ι → ℕ → ℕ) :
    ∃ g, ∀ i, EventuallyLE (f i) g := by
  by_contra hn
  apply hi.not_ge
  apply le_trans _ (mk_range_le (f := f))
  apply csInf_le'
  exact ⟨range f,fun ⟨g,hg⟩ => hn ⟨g,fun i => hg _ (mem_range_self i)⟩,rfl⟩

def hull (f : ℕ → ℕ) (n : ℕ) := max n ((Finset.range (n+1)).sup f)

theorem le_hull (f : ℕ → ℕ) {i n : ℕ} (h : i ≤ n) : f i ≤ hull f n :=
  (Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))).trans (le_max_right _ _)

def hard (f : ℕ → ℕ) := avoid (fun _ _ => false) (hull f)

/-- If the proposed bound fails infinitely often, copy the target patterns
on separated windows, leaving a true bit just after each copied window. -/
theorem hard_bound {p : Pattern} {f g : ℕ → ℕ} (h : hard f ⊆ avoid p g) :
    EventuallyLE f (fun i => max i (g i)) := by
  classical
  let r := fun i => max i (g i)
  by_contra hn
  have step (k : ℕ) : ∃ i ≥ k, r i < f i := by
    by_contra! he
    exact hn ⟨k,he⟩
  choose next hnxt hgood using step
  let t : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (next 0) (fun _ i => next (r i + 2))
  have sep (i) : r (t i) + 2 ≤ t (i+1) := hnxt (r (t i) + 2)
  have good (i) : r (t i) < f (t i) := by
    cases i with
    | zero => exact hgood 0
    | succ i => exact hgood (r (t i) + 2)
  have hr (i) : t i ≤ r (t i) := le_max_left _ _
  have inc : StrictMono t := strictMono_nat_of_lt_succ (fun i => by
    have := sep i
    have := hr i
    omega)
  have gap {i j} (hij : i < j) : r (t i) + 2 ≤ t j :=
    (sep i).trans (inc.monotone hij)
  let W (a i : ℕ) := t i ≤ a ∧ a ≤ r (t i)
  have bit (a : ℕ) : ∃ b : Bool, (∀ i, W a i → b = p (t i) a) ∧
      ((¬ ∃ i, W a i) → b = true) := by
    rcases Classical.em (∃ i, W a i) with he | he
    · obtain ⟨j,hj⟩ := he
      refine ⟨p (t j) a,fun i hi => ?_,fun hn => (hn ⟨j,hj⟩).elim⟩
      unfold W at hj hi
      rcases lt_trichotomy j i with hl | rfl | hl
      · have := gap hl
        omega
      · rfl
      · have := gap hl
        omega
    · exact ⟨true,fun i hi => (he ⟨i,hi⟩).elim,fun _ => rfl⟩
  choose z patch outside using bit
  have out (i) : z (r (t i) + 1) = true := by
    apply outside
    rintro ⟨j,hj⟩
    unfold W at hj
    rcases lt_trichotomy i j with hl | rfl | hl
    · have := gap hl
      omega
    · omega
    · have := gap hl
      have := hr i
      omega
  have hz : z ∈ hard f := by
    refine ⟨0,fun n _ hh => ?_⟩
    rcases Classical.em (∃ i, W n i) with he | he
    · obtain ⟨i,hi,hi'⟩ := he
      have hfalse := hh _ (Nat.le_succ_of_le hi') ((good i).trans_le (le_hull f hi))
      exact Bool.noConfusion ((out i).symm.trans hfalse)
    · have heq := hh n le_rfl (le_max_left _ _)
      exact Bool.noConfusion ((outside n he).symm.trans heq)
  obtain ⟨N,hN⟩ := h hz
  exact hN (t N) (inc.id_le N) fun i hi hi' => patch i N ⟨hi,hi'.trans (le_max_right _ _)⟩

theorem add_category_le_b : additivity category ≤ boundingNumber := by
  obtain ⟨F,hF,hc⟩ := csInf_mem unboundedCardinals_nonempty
  rw [boundingNumber, ← hc]
  apply le_trans _ (mk_image_le (f := hard) (s := F))
  apply minimumSize_le (P := AddWitness category)
  constructor
  · rintro _ ⟨f,_,rfl⟩
    exact avoid_small _ _
  · intro hs
    obtain ⟨p,g,hg⟩ := category_basis hs
    exact hF ⟨_,fun f hf => hard_bound (p := p) (g := g)
      (fun _ hx => hg ⟨hard f,mem_image_of_mem _ hf,hx⟩)⟩

theorem d_le_cof_category : dominatingNumber ≤ cofinality category := by
  obtain ⟨A,hA,he⟩ := minimum_basis category
  choose p g hg using fun i : A => category_basis (s := i.val) (hA.1 _ i.property)
  let G (i : A) (n : ℕ) := max n (g i n)
  rw [← he]
  apply le_trans _ (mk_range_le (f := G))
  apply minimumSize_le (P := Dominating)
  intro f
  obtain ⟨a,ha,hs⟩ := hA.2 (hard f) (avoid_small _ _)
  exact ⟨_,mem_range_self (⟨a,ha⟩ : A),hard_bound (hs.trans (hg ⟨a,ha⟩))⟩

def gaps (g : ℕ → ℕ) := avoid (fun _ _ => false) g ∪ avoid (fun _ _ => true) id

theorem gaps_small (g) : category.Small (· ∈ gaps g) :=
  category.union_small (avoid_small _ _) (avoid_small _ _)

theorem gaps_code (x : Real₂) : ∃ f, ∀ g, EventuallyLE f g → x ∈ gaps g := by
  by_cases h : ∀ n, ∃ i ≥ n, x i = true
  · choose f hf hx using h
    refine ⟨f,fun g ⟨N,hN⟩ => Or.inl ⟨N,fun n hn hh => ?_⟩⟩
    exact Bool.noConfusion ((hx n).symm.trans (hh _ (hf n) (hN n hn)))
  · push Not at h
    obtain ⟨N,hN⟩ := h
    exact ⟨id,fun _ _ => Or.inr ⟨N,fun n hn hh => hN n hn (hh n le_rfl le_rfl)⟩⟩

theorem b_le_non_category : boundingNumber ≤ uniformity category := by
  obtain ⟨s,hs,he⟩ := minimum_positive category_admissible.1
  rw [← he]
  by_contra! hn
  choose f hf using fun x : s => gaps_code x.val
  obtain ⟨g,hg⟩ := bound_family hn f
  exact hs (category.subset_small (gaps_small g) (fun x hx => hf ⟨x,hx⟩ g (hg _)))

theorem cov_category_le_d : covering category ≤ dominatingNumber := by
  obtain ⟨D,hD,he⟩ := exists_minimum_dominating
  rw [← he]
  apply le_trans _ (mk_image_le (f := gaps) (s := D))
  apply minimumSize_le (P := Cover category)
  constructor
  · rintro _ ⟨g,_,rfl⟩
    exact gaps_small _
  · apply eq_univ_of_forall
    intro x
    obtain ⟨f,hf⟩ := gaps_code x
    obtain ⟨g,hg,h⟩ := hD f
    exact ⟨_,mem_image_of_mem _ hg,hf g h⟩

end InfinitaryCombinatorics.Invariants.Cichon
