import Formalizations.UniversalNull.EncodedUnions

/-! A cover at one precision is a set of clopens containing the
empty set and closed under binary unions. Every member of the set
has small mass. No regularity of the set of points is assumed. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open TopologicalSpace
variable {M : Type u} [CompleteBooleanAlgebra M] {μ : Measure Bits}

variable {A : RealFamily M} {b : WindowBound M} {v : M} {j : ℕ}
    {R : Window → M}

def rowHit (R : Window → M) (x : ℕ → M) := ⨆ W, R W ⊓ inWindow x W

structure OpenLevel (A : RealFamily M) (b : WindowBound M) (v : M) (j : ℕ)
    (R : Window → M) : Prop where
  empty : v ≤ R ⊥
  join : ∀ W V, v ⊓ R W ⊓ R V ≤ R (W ⊔ V)
  small : ∀ W, v ⊓ R W ≤ b.allow j W
  cover : ∀ x, v ⊓ A.val x ≤ rowHit R x

theorem OpenLevel.replace {d : WindowBound M} (h : OpenLevel A b v j R)
    (e : ∀ W, v ⊓ b.allow j W = v ⊓ d.allow j W) : OpenLevel A d v j R :=
  ⟨h.empty,h.join,fun W => ((le_inf inf_le_left (h.small W)).trans_eq
    (e W)).trans inf_le_right,h.cover⟩

def NullHull.row (H : NullHull 0 M) (j : ℕ) (W : Window) :=
  ⨆ n, ⨆ V : {V : Window // W ≤ V}, H.val j n V.val

theorem NullHull.row_read (H : NullHull 0 M) (j : ℕ) (W : Window) :
    ∀ᶠ w in residual (Point M), w (H.row j W) ↔ ∃ n, W ≤ H.read w j n := by
  let g (n : ℕ) (V : {V : Window // W ≤ V}) := H.val j n V.val
  filter_upwards [H.decides,stone_exists (fun n => ⨆ V, g n V),
      eventually_countable_forall.mpr (fun n => stone_exists (g n))] with w h e t
  change w (⨆ n, ⨆ V, g n V) ↔ _
  rw [e]
  refine exists_congr (fun n => ?_)
  rw [t n]
  refine ⟨?_,fun k => ⟨⟨_,k⟩,(h j n _).mpr rfl⟩⟩
  rintro ⟨V,k⟩
  rw [(h _ _ _).mp k]
  exact V.property

theorem NullHull.row_level (H : NullHull 0 M)
    (fits : ∀ j n W, H.val j n W ≤ b.allow j W)
    (d : b.Diffuse) (z : ∀ x, v ⊓ A.val x ≤ H.belongs x) (j : ℕ) :
    OpenLevel A b v j (H.row j) := by
  constructor
  · apply (trace_residual_le _ _).mp
    filter_upwards [H.row_read j ⊥] with w r _
    exact r.mpr ⟨0,bot_le⟩
  · intro W V
    apply (trace_residual_le _ _).mp
    filter_upwards [H.row_read j W,H.row_read j V,H.row_read j (W ⊔ V),H.valid]
      with w a f g e l
    rw [InfHomClass.map_inf,InfHomClass.map_inf] at l
    obtain ⟨n,u⟩ := a.mp l.1.2
    obtain ⟨m,k⟩ := f.mp l.2
    exact g.mpr ⟨max n m,sup_le (u.trans (e.2 j (le_max_left _ _)))
      (k.trans (e.2 j (le_max_right _ _)))⟩
  · intro W
    apply (trace_residual_le _ _).mp
    filter_upwards [H.row_read j W,d,H.decides] with w a h f l
    rw [InfHomClass.map_inf] at l
    obtain ⟨n,k⟩ := a.mp l.2
    obtain ⟨ν,_,_,t⟩ := h
    exact (t _ _).mpr ((measure_mono (SetLike.coe_subset_coe.mpr k)).trans
      ((t _ _).mp ((trace_le _ _).mpr (fits j n _) ((f _ _ _).mpr rfl))))
  intro x
  refine (z x).trans ((iInf_le _ j).trans (iSup_le fun n => ?_))
  exact iSup_mono fun W => inf_le_inf_right _
    (le_iSup_of_le n (le_iSup_of_le ⟨W,le_rfl⟩ le_rfl))

theorem RealFamily.NullAt.levels (d : b.Diffuse) (h : A.NullAt b v) :
    ∀ j, ∃ R, OpenLevel A b v j R := by
  obtain ⟨H,rfl,k⟩ := h
  exact fun j => ⟨_,H.shell.row_level H.fits d k j⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
