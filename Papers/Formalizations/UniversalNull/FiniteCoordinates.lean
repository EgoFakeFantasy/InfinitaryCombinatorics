import Formalizations.UniversalNull.ClopenExtension
import Formalizations.UniversalNull.FairProduct

/-! Uniform finite-coordinate tests on Cantor space. A cylinder of
depth k+1 is specified by coordinates zero through k, inclusive. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open TopologicalSpace
variable {M : Type u} [CompleteBooleanAlgebra M] {μ : Measure Bits}

def prefixCell (k : ℕ) (x : Bits) : Window :=
  ⟨restrictBits (k+1) ⁻¹' {restrictBits (k+1) x},
    (isClopen_discrete _).preimage (continuous_pi fun i => continuous_apply i.val)⟩

def SameThrough (k : ℕ) (x y : Bits) : Prop := ∀ n ≤ k, x n = y n

def Narrow (k : ℕ) (W : Window) : Prop :=
  ∀ n ≤ k, ∀ x ∈ W, ∀ y ∈ W, x n = y n

theorem mem_prefixCell {k : ℕ} {x y : Bits} :
    x ∈ prefixCell k y ↔ SameThrough k x y := by
  change restrictBits (k+1) x = restrictBits (k+1) y ↔ _
  exact ⟨fun e n h => congrFun e ⟨n,Nat.lt_succ_of_le h⟩,
    fun e => funext fun i => e i.val (Nat.le_of_lt_succ i.isLt)⟩

theorem prefixCell_narrow (k : ℕ) (x : Bits) : Narrow k (prefixCell k x) :=
  fun n h _ a _ b => (mem_prefixCell.mp a n h).trans (mem_prefixCell.mp b n h).symm

theorem finite_refinement (U : Bits → Window) (h : ∀ x, x ∈ U x) :
    ∃ k, ∀ x, ∃ y, ∀ z, SameThrough k x z → z ∈ U y := by
  classical
  choose n s using fun x => prefix_in_window (h x)
  have m (x) : x ∈ prefixCell (n x) x := mem_prefixCell.mpr fun _ _ => rfl
  obtain ⟨t,l⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (prefixCell (n x) x : Set Bits))
    (fun x => (prefixCell _ _).isClopen.isOpen)
    (fun x _ => mem_iUnion.mpr ⟨x,m x⟩)
  refine ⟨t.sup n,fun x => ?_⟩
  obtain ⟨y,g⟩ := mem_iUnion.mp (l (mem_univ x))
  obtain ⟨hy,xy⟩ := mem_iUnion.mp g
  refine ⟨y,fun z xz => s y z ?_⟩
  funext i
  have b : i.val ≤ n y := i.isLt.le
  exact (xz _ (b.trans (Finset.le_sup hy))).symm.trans (mem_prefixCell.mp xy i.val b)

theorem window_determined (W : Window) :
    ∃ k, ∀ x y, SameThrough k x y → (x ∈ W ↔ y ∈ W) := by
  classical
  let U (x : Bits) := if x ∈ W then W else Wᶜ
  have h (x) : x ∈ U x := by
    by_cases e : x ∈ W
    · rwa [show U x = W from if_pos e]
    rw [show U x = Wᶜ from if_neg e]
    exact e
  obtain ⟨k,g⟩ := finite_refinement U h
  refine ⟨k,fun x y a => ?_⟩
  obtain ⟨z,s⟩ := g x
  have i := s x (fun _ _ => rfl)
  have j := s y a
  by_cases e : z ∈ W
  · rw [show U z = W from if_pos e] at i j
    exact iff_of_true i j
  rw [show U z = Wᶜ from if_neg e] at i j
  exact iff_of_false i j

theorem narrow_haar (k : ℕ) (W : Window) (h : Narrow k W) :
    cantorHaar (W : Set Bits) ≤ budget k := by
  rcases (W : Set Bits).eq_empty_or_nonempty with e|⟨x,hx⟩
  · simp [e]
  have s : (W : Set Bits) ⊆ prefixCell k x :=
    fun y hy => mem_prefixCell.mpr fun n l => h n l y hy x hx
  exact (measure_mono s).trans_eq (cantorHaar_prefix _ _)

theorem narrow_diffuse [IsFiniteMeasure μ] :
    NoAtoms μ ↔ ∀ j, ∃ k, ∀ W : Window, Narrow k W → μ (W : Set Bits) ≤ budget j := by
  constructor
  · intro a j
    letI := Transport.null_singletons μ
    choose U h b using fun x => small_window (μ := μ) x j
    obtain ⟨k,g⟩ := finite_refinement U h
    refine ⟨k,fun W w => ?_⟩
    rcases (W : Set Bits).eq_empty_or_nonempty with e|⟨x,hx⟩
    · simp [e]
    obtain ⟨y,s⟩ := g x
    exact (measure_mono (show (W : Set Bits) ⊆ U y from
      fun z hz => s z (fun n l => w n l x hx z hz))).trans (b y)
  intro a
  haveI : NullSingletonClass μ := by
    constructor
    intro x
    by_contra pos
    obtain ⟨j,h⟩ := small_budget (pos_iff_ne_zero.mpr pos)
    obtain ⟨k,m⟩ := a j
    have s : ({x} : Set Bits) ⊆ prefixCell k x :=
      singleton_subset_iff.mpr (mem_prefixCell.mpr fun _ _ => rfl)
    exact h.not_ge ((measure_mono s).trans (m _ (prefixCell_narrow k x)))
  exact Transport.atomless_of_null_singletons μ

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
