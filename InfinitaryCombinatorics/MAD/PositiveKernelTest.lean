import InfinitaryCombinatorics.MAD.PositiveOpenKernel
import InfinitaryCombinatorics.MAD.PositiveBaireKernel
import InfinitaryCombinatorics.MAD.SmallOpenTraces
import InfinitaryCombinatorics.MAD.BlockExceptions

/-!
# Avoidance with no bound on the number of generators

On a closed remainder, failure of uniform boundedness initially holds
only on sets positive for the generated ideal. Separating block traces
leaves only countably many exceptional generators per basic open set.
Avoid them simultaneously to test *all* positive sets for the base
ideal, and then apply Baire category.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal SetIdeal.BlockPresentation TopologicalSpace

variable {J : SetIdeal ℕ} {C : ℕ → Set ℕ} {B : ℕ → ℕ → Set ℕ → Prop}
  {A : Set (Set ℕ)} {Z : Set ℕ} {X : Type} [TopologicalSpace X] {D : X → Set ℕ}

private theorem dense_of_unbounded [BaireSpace X] (h : BlockPresentation J C B)
    (op : ∀ n, IsOpen {p | n ∈ D p})
    (good : ∀ U : Set X, IsOpen U → U.Nonempty → ¬ Bounded C B D U Z) :
    Dense {p | Positive J (D p ∩ Z)} := by
  let V (k : ℕ) := {p | ∀ n, B k n ((D p ∩ Z) ∩ C n)}
  have op' (i : ℕ) : IsOpen {p | i ∈ D p ∩ Z} := by
    by_cases m : i ∈ Z
    · simpa [m] using op i
    · simp [m]
  have opened (k) : IsOpen (V k)ᶜ := by
    apply isOpen_compl_iff.mpr
    change IsClosed {p | ∀ n, B k n ((D p ∩ Z) ∩ C n)}
    rw [ofPred_forall]
    exact isClosed_iInter fun n =>
      closed_finite_test (fun p => D p ∩ Z) op' (h.finite n) (B := B k n) h.down
  have dense (k) : Dense (V k)ᶜ := by
    apply dense_iff_inter_open.mpr
    intro U ou nu
    by_contra ne
    exact good U ou nu ⟨k,fun p hp => Classical.byContradiction fun hn =>
      ne ⟨p,hp,hn⟩⟩
  apply (dense_iInter_of_isOpen_nat opened dense).mono
  intro p hp small
  obtain ⟨k,pass⟩ := (h.small _).mp small
  exact mem_iInter.mp hp k pass

variable [SecondCountableTopology X]

private theorem no_uniform_remainder [BaireSpace X] [Nonempty X]
    (h : BlockPresentation J C B) (hj : Admissible J) (ha : ADMod J A)
    (hz : Positive (generatedMod J A) Z)
    (op : ∀ n, IsOpen {p | n ∈ D p})
    (hs : ∀ p, (generatedMod J A).Small (· ∈ (D p ∩ Z : Set ℕ)))
    (good : ∀ U : Set X, IsOpen U → U.Nonempty → ∀ W ⊆ Z,
      Positive (generatedMod J A) W → ¬ Bounded C B D U W) : False := by
  obtain ⟨Y,sub,pos,all⟩ := ha.shrink_bad hj h.fsigma.positivePseudointersections hz
    (Bounded C B D) (fun s => h.restrict_domain s) (fun s => restrict_parameters s)
    good (fun U hu ne => ha.countable_bounded_traces h hj (good U hu ne))
  apply ha.no_baire_kernel_of_open pos h.fsigma D
    (fun p => (generatedMod J A).subset_small (hs p) fun _ m => ⟨m.1,sub m.2⟩) op
  intro W w pw
  exact dense_of_unbounded h op fun U hu ne => all U hu ne W w pw

/-- Simultaneous avoidance of all outputs. The coordinates need only
have open membership tests. Only the traces on Z need to be small. -/
theorem ADMod.avoid_open_traces (ha : ADMod J A)
    (h : BlockPresentation J C B) (hj : Admissible J)
    (hb : ∀ F : Set X, IsClosed F → BaireSpace F)
    (hz : Positive (generatedMod J A) Z)
    (op : ∀ n, IsOpen {p | n ∈ D p})
    (hs : ∀ p, (generatedMod J A).Small (· ∈ (D p ∩ Z : Set ℕ))) :
    ∃ Y ⊆ Z, Positive (generatedMod J A) Y ∧
      ∀ p, J.Small (· ∈ (Y ∩ D p : Set ℕ)) := by
  have proper : (generatedMod J A).IsProper :=
    fun t => hz ((generatedMod J A).subset_small t fun _ _ => trivial)
  obtain ⟨W,sub,pos,F,hF,out,good⟩ := exists_positive_open_kernel
    (generatedMod_admissible hj proper) (ha.generatedMod_pPlus hj h.fsigma.positivePseudointersections)
    (Bounded C B D) (fun t => h.restrict_almost hj t) (fun s => restrict_parameters s) hz
  have empty : ¬ F.Nonempty := by
    intro ne
    have : BaireSpace F := hb _ hF
    have : Nonempty F := ne.to_subtype
    apply no_uniform_remainder (D := fun p : F => D p.val) h hj ha pos
      (fun i => (op i).preimage continuous_subtypeVal)
      (fun p => (generatedMod J A).subset_small (hs p.val) fun _ t => ⟨t.1,sub t.2⟩)
    intro U hu nu T t pt b
    obtain ⟨V,hv,rfl⟩ := isOpen_induced_iff.mp hu
    obtain ⟨p,hp⟩ := nu
    obtain ⟨k,hk⟩ := b
    exact good V hv ⟨p.val,p.property,hp⟩ T t pt
      ⟨k,fun r hr => hk ⟨r,hr.1⟩ hr.2⟩
  refine ⟨W,sub,pos,fun p => ?_⟩
  obtain ⟨k,hk⟩ := out p (fun m => empty ⟨p,m⟩)
  rw [inter_comm]
  exact (h.small _).mpr ⟨k,hk p rfl⟩

end InfinitaryCombinatorics.MADTheory
