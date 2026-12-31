import Formalizations.UniversalNull.WindowPath
import Formalizations.UniversalNull.LimsupHull

/-! One family of ground Borel codes suffices for every preparation
condition. The name selected inside a charged top hits one of these
sets and avoids the prescribed ordinary null hull. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open TopologicalSpace

variable {M N : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N]
open Relative
variable {i : CompleteLatticeHom M N} {H : ℕ → ℕ → N}


variable {μ : Measure Bits} {b : WindowBound M} {x : Point M}

open ProbabilityTheory
variable (ρ : Measure Bool) [IsProbabilityMeasure ρ]

variable (H₀ : NullHull 0 M)

def Digits.ground (M : Type u) [CompleteBooleanAlgebra M] (g : ℕ → ℕ) : Digits M where
  val j n := if g j = n then ⊤ else ⊥
  total j := top_unique (le_iSup_of_le (g j) (by simp))
  sep j n m h := by
    split
    · rename_i e
      simp [e,h]
    simp

def groundLimsup (M : Type u) [CompleteBooleanAlgebra M] (μ : Measure Bits)
    (g : ℕ → ℕ) : RealFamily M :=
  RealFamily.ofBound (WindowBound.constant M μ) (Digits.ground M g)

theorem groundLimsup_null (M : Type u) [CompleteBooleanAlgebra M] (μ : Measure Bits)
    [IsProbabilityMeasure μ] [NoAtoms μ] (g : ℕ → ℕ) :
    (groundLimsup M μ g).NullAt (WindowBound.constant M μ) ⊤ := by
  obtain ⟨L,d,k⟩ := WindowBound.limsup_hull _ (Digits.ground M g)
    (WindowBound.constant_diffuse M μ)
  exact ⟨L,d,fun y => inf_le_right.trans (k y)⟩

theorem groundLimsup_full (μ : Measure Bits) {g : ℕ → ℕ} {y : ℕ → M}
    (t : ∀ n, μ (windowAt (g n) : Set Bits) ≤ budget n)
    (e : ∀ᶠ w in residual (Point M), ∀ l, ∃ n ≥ l, pointName y w ∈ windowAt (g n)) :
    (groundLimsup M μ g).val y = ⊤ := by
  apply top_unique
  apply (trace_residual_le _ _).mp
  let b := WindowBound.constant M μ
  let d := Digits.ground M g
  filter_upwards [e,stone_limsup (b.hit d y)] with w h l _
  apply l.mpr
  intro i
  obtain ⟨n,u,z⟩ := h i
  have m : w (inWindow y (windowAt (g n))) :=
    (Set.ext_iff.mp (trace_window y _) w).mpr z
  refine ⟨n,u,(trace_le _ _).mpr (le_iSup
    (fun j => (d.val n j ⊓ b.allow n (windowAt j)) ⊓ inWindow y (windowAt j)) (g n)) ?_⟩
  simp only [d,b,Digits.ground,WindowBound.constant,if_pos (t n),if_true,top_inf_eq]
  exact m

theorem BoundedHull.escape_ground [NullSingletonClass (bits ρ)] (L : BoundedHull M)
    (l : L.bound = WindowBound.constant M (bits ρ)) (s : Charged M) :
    ∃ g : ℕ → ℕ, ∃ y : ℕ → M, (groundLimsup M (bits ρ) g).val y = ⊤ ∧
      L.shell.belongs y = ⊥ := by
  have a : ∀ᶠ w in residual (Point M), ValidHull (bits ρ) (L.shell.read w) := by
    filter_upwards [L.valid] with w h
    exact h _ (l.symm ▸ WindowBound.constant_reads _ _)
  obtain ⟨V,e,r⟩ := L.shell.dense_windows ρ s
  obtain ⟨y,h,g⟩ := L.shell.path_name V (bits ρ) (L.shell.remainder_pos a) r
  choose f b using fun n => windowAt_surj (V n)
  refine ⟨f,y,groundLimsup_full _ ?_ ?_,h⟩
  · intro n; rw [b]; exact e n
  simp_rw [b]
  exact g

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
