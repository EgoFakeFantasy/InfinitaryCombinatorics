import Formalizations.UniversalNull.GroveFresh
import Formalizations.UniversalNull.JointTests

/-! A single sequence of digits at the upper algebra. On a fresh
key the projection of each specified digit covers the same lower
condition. This uses only the full-support probability on the naturals. -/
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
variable (a : Measure ℕ) [IsProbabilityMeasure a] (ha : ∀ i, 0 < a {i})

structure Digits (M : Type u) [CompleteBooleanAlgebra M] where
  val : ℕ → ℕ → M
  total : ∀ j, (⨆ n, val j n) = ⊤
  sep : ∀ j n m, n ≠ m → val j n ⊓ val j m = ⊥

def Digits.up (d : Digits M) (f : CompleteLatticeHom M N) : Digits N where
  val j n := f (d.val j n)
  total j := by rw [← _root_.map_iSup,d.total,TopHomClass.map_top]
  sep j n m h := by rw [← InfHomClass.map_inf,d.sep _ _ _ h,BotHomClass.map_bot]

theorem digits_complete (v : ℕ → ℕ → M) (sep : ∀ j n m, n ≠ m → v j n ⊓ v j m = ⊥) :
    ∃ d : Digits M, ∀ j n, v j n ≤ d.val j n := by
  let w (j n : ℕ) := v j n ⊔ if n = 0 then (⨆ k, v j k)ᶜ else ⊥
  have t (j) : (⨆ n, w j n) = ⊤ := by
    apply top_unique
    rw [← show (⨆ k, v j k) ⊔ (⨆ k, v j k)ᶜ = ⊤ from sup_compl_eq_top]
    refine sup_le (iSup_mono fun _ => le_sup_left) (le_iSup_of_le 0 ?_)
    simp [w]
  have z (j n) : v j n ⊓ (⨆ k, v j k)ᶜ = ⊥ :=
    disjoint_iff.mp (disjoint_compl_right.mono_left (le_iSup _ _))
  have p (j n m) (h : n ≠ m) : w j n ⊓ w j m = ⊥ := by
    by_cases hn : n = 0
    · have hm : m ≠ 0 := fun e => h (hn.trans e.symm)
      rw [inf_comm]
      simp [w,hm,hn,inf_sup_left,sep _ _ _ hm,z]
    by_cases hm : m = 0
    · simp [w,hn,hm,inf_sup_left,sep _ _ _ hn,z]
    simp [w,hn,hm,sep _ _ _ h]
  exact ⟨⟨w,t,p⟩,fun _ _ => le_sup_left⟩

theorem digit_sep (M : Type u) [CompleteBooleanAlgebra M] {m n : ℕ} (h : m ≠ n) :
    inputEvent a M {m} ⊓ inputEvent a M {n} = ⊥ := by
  obtain ⟨u,e⟩ := (JointSet.input (μ := a) (M := M) (measurableSet_singleton m)).inter
    (JointSet.input (measurableSet_singleton n))
  apply (present a M).injective
  rw [e,BotHomClass.map_bot]
  apply bot_unique
  change event (order a M) _ u ≤ event (order a M) ∅ MeasurableSet.empty
  apply (event_le _).mpr
  exact Eventually.of_forall fun _ z => (h (Eq.trans (Eq.symm z.1) z.2)).elim

include ha in
theorem digit_full (M : Type u) [CompleteBooleanAlgebra M] (n : ℕ) :
    project (extend a M) (inputEvent a M {n}) = ⊤ := by
  apply top_unique
  apply (trace_residual_le _ _).mp
  filter_upwards [(fullProbability a M).property.support (inputEvent a M {n})] with x h _
  apply h.mp
  change 0 < (distribution a M).p x (present _ _ (inputEvent a M {n}))
  rw [inputEvent,OrderIso.apply_symm_apply,Law.test_mass _ (measurableSet_singleton n)]
  exact ha n

include ha in
theorem grove_digits (M : Type u) [CompleteBooleanAlgebra M] :
    ∃ d : Digits (GroveBA (extend a M)), Often (Grove.base (extend a M)) d.val := by
  let f := extend a M
  let v j n := Grove.letter f j (inputEvent a M {n})
  obtain ⟨d,t⟩ := digits_complete v
    (fun j _ _ h => Grove.letter_disjoint f j (digit_sep a M h))
  refine ⟨d,fun y ny l => ?_⟩
  obtain ⟨j,lj,z,nz,m⟩ := Grove.fresh f y ny l
  exact ⟨j,lj,z,nz,fun n => (m _ (digit_full a ha M n)).trans
    ((Relative.proj_gc _).monotone_l (inf_le_inf le_rfl (t j n)))⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
