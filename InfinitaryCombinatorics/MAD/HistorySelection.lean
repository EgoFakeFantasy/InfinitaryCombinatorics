import InfinitaryCombinatorics.MAD.HistoryCompilation
import InfinitaryCombinatorics.MAD.DenseProducts

/-!
# Selecting one set of indices for an adaptive history

At length ω₁ the fixed-product reduction has a converse using
nonadaptive questions. A binary tree with no infinite follower gives
an obstruction even for zero-dimensional compact factors.
-/

namespace InfinitaryCombinatorics.MADTheory.History
open Set Cardinal Invariants Filter Topology
universe u
variable {k : Kind} {μ : Cardinal.{0}}

/-- The same set of indices realizes the entire transcript. -/
theorem Protocol.Compiled.select {Q : Type u} {D : Q → Test k} {I : Type}
    [LinearOrder I] [WellFoundedLT I] {P : Protocol D I} (compiled : P.Compiled μ)
    (prod : SmallProductsSeqCompact (Fits k) (Order.succ μ)) :
    ∃ S : Set ℕ, S.Infinite ∧ ∃ h, P.Solves S h := by
  obtain ⟨A,w,size,success⟩ := compiled
  let : ∀ a, TopologicalSpace (w a).X := fun a => (w a).top
  let : SeqCompactSpace (∀ a, (w a).X) :=
    prod A (fun a => (w a).X) (Order.lt_succ_iff.mpr size) (fun a => (w a).fits)
  let v (n : ℕ) (a : A) := (w a).seq n
  obtain ⟨S,mem,_⟩ := (denseOpen_convergentIndexSets v).2.2 _ infinite_univ
  exact ⟨S,mem.1,P.play S,success S mem.1 mem.2⟩

/-- Selection for all questions with small labels and arbitrary
dependence on the full earlier history at each countable stage. -/
def SelectsOmegaOne (k : Kind) : Prop :=
  ∀ (Q : Type) (D : Q → Test k) (P : Protocol D OmegaOne),
    ∃ S : Set ℕ, S.Infinite ∧ ∃ h, P.Solves S h

theorem SelectsOmegaOne.products (run : SelectsOmegaOne k) :
    SmallProductsSeqCompact (Fits k) (Order.succ ℵ₁) := by
  classical
  intro A X t size good
  constructor
  intro u _
  rcases isEmpty_or_nonempty A with empty | ne
  · exact ⟨u 0,mem_univ _,id,strictMono_id,tendsto_pi_nhds.mpr fun i => isEmptyElim i⟩
  obtain ⟨e⟩ : Nonempty (A ↪ OmegaOne) :=
    (Order.lt_succ_iff.mp size).trans_eq (mk_ord_toType _).symm
  let q := Function.invFun e
  let D (a : A) : Test k := ⟨X a,t a,good a,fun n => u n a⟩
  let P : Protocol D OmegaOne := ⟨fun i _ => q i⟩
  obtain ⟨S,inf,h,sol⟩ := run A D P
  have conv (a : A) : (D a).converges S := by
    have eq : (h (e a)).1 = a :=
      (sol (e a)).1.trans (Function.leftInverse_invFun e.injective a)
    rw [← eq]
    exact ⟨_,(sol (e a)).2⟩
  let x : ∀ a, X a := fun a => (D a).answer S
  have lim : S ∈ convergenceClass u x :=
    convergenceClass_pi.mpr fun a => (D a).limits_answer (conv a)
  obtain ⟨g,hg,sub,_⟩ := thin_gaps inf id
  refine ⟨x,mem_univ _,g,hg,tendsto_def.mpr ?_⟩
  intro W hw
  obtain ⟨b,hb⟩ := (lim W hw).bddAbove
  apply (hg.tendsto_atTop.eventually (eventually_gt_atTop b)).mono
  intro n hn
  exact of_not_not fun miss => hn.not_ge (hb ⟨sub (mem_range_self n),miss⟩)

theorem selectsOmegaOne_iff_products (k : Kind) (big : boundingNumber ≤ ℵ₁) :
    SelectsOmegaOne k ↔ SmallProductsSeqCompact (Fits k) (Order.succ ℵ₁) :=
  ⟨SelectsOmegaOne.products,fun prod _ _ P => (P.compile_omega_one big).select prod⟩

theorem selectsOmegaOne_iff_lt_sigma (big : boundingNumber ≤ ℵ₁) :
    SelectsOmegaOne .countablyCompact ↔ ℵ₁ < sigma := by
  have eq : Fits .countablyCompact = FirstCountableCountablyCompactT2 :=
    funext fun X => funext fun T => propext (fits_countablyCompact X T)
  rw [selectsOmegaOne_iff_products _ big,eq,smallProductsSeqCompact_iff_le_sigma,Order.succ_le_iff]

theorem selectsOmegaOne_iff_lt_sigmaK (big : boundingNumber ≤ ℵ₁) :
    SelectsOmegaOne .compact ↔ ℵ₁ < sigmaK := by
  have eq : Fits .compact = FirstCountableCompactT2 :=
    funext fun X => funext fun T => propext (fits_compact X T)
  rw [selectsOmegaOne_iff_products _ big,eq,smallProductsSeqCompact_iff_le_sigmaK,Order.succ_le_iff]

/-- Each earlier Boolean answer is available to the next cut. -/
abbrev BinaryCuts := ∀ i : OmegaOne, (Iio i → Bool) → ℕ → Bool

def HasFollower (cuts : BinaryCuts) : Prop :=
  ∃ S : Set ℕ, S.Infinite ∧ ∃ bit : OmegaOne → Bool,
    ∀ i, AlmostSubset S {n | cuts i (fun j => bit j.val) n = bit i}

theorem SelectsOmegaOne.hasFollower (run : SelectsOmegaOne k) (cuts : BinaryCuts) :
    HasFollower cuts := by
  let D (q : ℕ → Bool) : Test k :=
    ⟨Bool,inferInstance,⟨inferInstance,inferInstance,inferInstance,
      fun _ => inferInstance,fun _ => inferInstance⟩,q⟩
  let P : Protocol D OmegaOne := ⟨fun i h => cuts i (fun j => (h j).2)⟩
  obtain ⟨S,inf,h,sol⟩ := run _ D P
  let bit (i : OmegaOne) : Bool := (h i).2
  refine ⟨S,inf,bit,fun i => ?_⟩
  have lim : S ∈ convergenceClass (h i).1 (bit i) := (sol i).2
  have eq : (h i).1 = cuts i (fun j => bit j.val) := (sol i).1
  rw [eq] at lim
  exact lim _ ((isOpen_discrete ({bit i} : Set Bool)).mem_nhds (mem_singleton _))

theorem sigma_eq_aleph_one_of_no_follower (big : boundingNumber ≤ ℵ₁)
    {cuts : BinaryCuts} (bad : ¬ HasFollower cuts) :
    sigma = ℵ₁ ∧ sigmaK = ℵ₁ ∧
      ¬ SmallProductsSeqCompact (Fits .zeroCompact) (Order.succ ℵ₁) := by
  have le : sigmaK ≤ ℵ₁ := le_of_not_gt fun gt =>
    bad (((selectsOmegaOne_iff_lt_sigmaK big).mpr gt).hasFollower cuts)
  exact ⟨le_antisymm (sigma_bounds.2.1.trans le) sigma_bounds.1,
    le_antisymm le (sigma_bounds.1.trans sigma_bounds.2.1),
    fun prod => bad (((selectsOmegaOne_iff_products .zeroCompact big).mpr prod).hasFollower cuts)⟩

end InfinitaryCombinatorics.MADTheory.History
