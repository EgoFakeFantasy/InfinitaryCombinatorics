import Formalizations.UniversalNull.SumInputExt

/-! The two readings of three blocks agree after exchanging the first
two. Equality is on the whole algebra, including arbitrary dependence
between the blocks and the original ground. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Birth
open scoped InfinitaryCombinatorics.Forcing
variable {Z : Type u} [TopologicalSpace Z] {I J K : Type}

open MassOp

variable {M N : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N]
variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})


variable (I F J : Type) [Fintype I] [Fintype F] [Fintype J]

def splitThree (M : Type u) [CompleteBooleanAlgebra M] :=
  (splitTuple (Extension (inputs b a I) M) b a F J).comp (splitTuple M b a I (F ⊕ J))

set_option maxHeartbeats 1000000 in
theorem split_three_paths (v : Extension (inputs b a (I ⊕ (F ⊕ J))) M) :
    rebase (inputs b a J) (asComplete (exchange (inputs b a F) (inputs b a I) M))
      (splitThree b a F I J M (pickInputs b a (swapHead I F J).toEmbedding M v)) =
      splitThree b a I F J M v := by
  let e := asComplete (exchange (inputs b a F) (inputs b a I) M)
  let f := (rebase (inputs b a J) e).comp
    ((splitThree b a F I J M).comp (pickInputs b a (swapHead I F J).toEmbedding M))
  let g := splitThree b a I F J M
  have h : f = g := by
    apply sum_ext b a
    · intro x
      simp only [f,g,splitThree,CompleteLatticeHom.comp_apply,pick_swap_left,split_extra,
        split_rebase,split_prefix,rebase_comm,split_base,e,asComplete_apply,exchange_second]
    have q : f.comp (pickInputs b a (inRight I (F ⊕ J)) M) =
        g.comp (pickInputs b a (inRight I (F ⊕ J)) M) := by
      apply sum_ext b a
      · intro x
        simp only [f,g,splitThree,CompleteLatticeHom.comp_apply,pick_swap_mid,split_extra,
          split_rebase,split_prefix,rebase_comm,split_base,e,asComplete_apply,exchange_first]
      intro x
      simp only [f,g,splitThree,CompleteLatticeHom.comp_apply,pick_swap_end,split_extra,
        split_rebase,rebase_comp]
      have eq : e.comp ((rebase (inputs b a I) (extend (inputs b a F) M)).comp
            (extend (inputs b a I) M)) =
          (rebase (inputs b a F) (extend (inputs b a I) M)).comp (extend (inputs b a F) M) := by
        apply CompleteLatticeHom.ext
        intro y
        rw [CompleteLatticeHom.comp_apply,CompleteLatticeHom.comp_apply,CompleteLatticeHom.comp_apply,
          rebase_comm,rebase_comm]
        exact (exchange_first (inputs b a I) (extend (inputs b a F) M y)).trans
          (rebase_comm _ _ _)
      rw [eq]
    exact DFunLike.congr_fun q
  exact DFunLike.congr_fun h v

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
