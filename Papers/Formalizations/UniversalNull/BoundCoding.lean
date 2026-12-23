import Formalizations.UniversalNull.NoDominating

/-! Transport the domination obstruction across the small presentation
of the actual forcing completion. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal
variable {I : Type u} {s : CutLaw} {Ω : Type u} [LinearOrder Ω]
variable {p q : Prep s Ω} {v : p.Q} {B : Completion (Joint s Ω)}

universe v
variable {M : Type*} {N : Type v} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N]

def Digits.rename (e : M ≃o N) (d : Digits M) : Digits N where
  val j n := e (d.val j n)
  total j := by rw [← e.map_iSup,d.total,TopHomClass.map_top]
  sep j n m h := by rw [← InfHomClass.map_inf,d.sep _ _ _ h,BotHomClass.map_bot]

theorem Digits.rename_major (e : M ≃o N) (d : Digits M) (x : ℕ → N) :
    e.symm ((d.rename e).major.val x) = d.major.val (e.symm ∘ x) := by
  simp only [major,RealFamily.diff,jump,above,rename,Function.comp_apply,e.symm.map_iSup,
    e.symm.map_iInf,InfHomClass.map_inf,map_compl',e.symm_apply_apply]

theorem NoDom.rename (h : NoDom M I) (e : M ≃o N) : NoDom N I := by
  intro F b a
  apply e.symm.injective
  rw [BotHomClass.map_bot]
  refine h (fun i => e.symm ∘ F i) _ (fun d => ?_)
  have r := e.symm.monotone (a (d.rename e))
  rw [e.symm.map_iSup] at r
  exact r.trans (iSup_mono fun i => (d.rename_major e (F i)).le)

theorem set_no_dom : NoDom SetAlgebra CoverIndex :=
  ((small_wide fairLaw).no_dom (small_enough fairLaw) cover_size.le).rename
    (codedCompletion fairLaw SetOrder)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
