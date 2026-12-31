import Formalizations.UniversalNull.StonePull
import Formalizations.UniversalNull.NullAlphabet

/-! Boolean membership in a clopen window, including naturality under
every complete embedding. Point names are arbitrary sequences of bits. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open TopologicalSpace

variable {M : Type u} {N : Type*} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N]
variable {i : CompleteLatticeHom M N} {H : ℕ → ℕ → N}

variable {μ : Measure Bits}

open Classical in
def pointName (x : ℕ → M) (w : Point M) : Bits := fun n => if w (x n) then true else false

theorem pointName_bit (x : ℕ → M) (w : Point M) (n : ℕ) :
    pointName x w n = true ↔ w (x n) := by simp [pointName]

theorem pointName_cont (x : ℕ → M) : Continuous (pointName x) := by
  apply continuous_pi
  intro n
  rw [continuous_iff_continuousAt]
  intro w
  by_cases h : w (x n)
  · have a : ∀ᶠ v in 𝓝 w, v (x n) := (trace_open _).mem_nhds h
    exact continuousAt_const.congr (f := fun _ => true)
      (a.mono fun v hv => ((pointName_bit x v n).mpr hv).symm)
  have a : ∀ᶠ v in 𝓝 w, ¬ v (x n) := (stoneLabel (x n)).property.1.isOpen_compl.mem_nhds h
  exact continuousAt_const.congr (f := fun _ => false)
    (a.mono fun v hv => by simp [pointName,hv])

def inWindow (x : ℕ → M) (W : Window) : M :=
  (stoneIso M).symm ⟨pointName x ⁻¹' (W : Set Bits),W.isClopen.preimage (pointName_cont x)⟩

theorem trace_window (x : ℕ → M) (W : Window) :
    traceSet (inWindow x W) = pointName x ⁻¹' (W : Set Bits) :=
  congrArg Subtype.val ((stoneIso M).apply_symm_apply _)

theorem inWindow_mono (x : ℕ → M) {V W : Window} (h : V ≤ W) :
    inWindow x V ≤ inWindow x W := by
  rw [← trace_le,trace_window,trace_window]
  exact Set.preimage_mono h

theorem inWindow_up (i : CompleteLatticeHom M N) (x : ℕ → M) (W : Window) :
    i (inWindow x W) = inWindow (i ∘ x) W := by
  apply (stoneIso N).injective
  apply Subtype.ext
  change stonePull i.toBoundedLatticeHom ⁻¹' traceSet (inWindow x W) =
    traceSet (inWindow (i ∘ x) W)
  rw [trace_window,trace_window]
  rfl

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
