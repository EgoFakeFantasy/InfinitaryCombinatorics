import Formalizations.UniversalNull.RelativePair

/-! Simultaneous separation on an arbitrary finite tuple in one
relative power. Each two-position projection is open. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open Relative
variable {R T : Type u} [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra T]
    (f : CompleteLatticeHom R T)

variable {I : Type} [Fintype I] (x : ℕ → T)

theorem different_open :
    IsOpen {z : FibrePoint f PairSlots | different x (z.slot (.inl ())) (z.slot (.inr ()))} := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro z ⟨n,h⟩
  let l : PairSlots := .inl ()
  let r : PairSlots := .inr ()
  by_cases a : z.slot l (x n)
  · have b : ¬ z.slot r (x n) := fun u => h (iff_of_true a u)
    refine ⟨_,?_,(side_open f l (x n)).inter (side_open f r (x n)ᶜ),
      a,show z.slot r (x n)ᶜ by rw [map_compl']; exact b⟩
    rintro y ⟨u,v⟩
    change y.slot r (x n)ᶜ at v
    rw [map_compl'] at v
    exact ⟨n,fun e => v (e.mp u)⟩
  have b : z.slot r (x n) := Classical.byContradiction fun u => h (iff_of_false a u)
  refine ⟨_,?_,(side_open f l (x n)ᶜ).inter (side_open f r (x n)),
    show z.slot l (x n)ᶜ by rw [map_compl']; exact a,b⟩
  rintro y ⟨u,v⟩
  change y.slot l (x n)ᶜ at u
  rw [map_compl'] at u
  exact ⟨n,fun e => u (e.mpr v)⟩

def twoAt {i j : I} (h : i ≠ j) : PairSlots ↪ I :=
  ⟨Sum.elim (fun _ => i) (fun _ => j),by
    rintro (⟨⟩|⟨⟩) (⟨⟩|⟨⟩) e
    · rfl
    · exact (h e).elim
    · exact (h e.symm).elim
    rfl⟩

theorem separated_tuple (c : Columns f f) (h : equalReal x c.left c.right = ⊥)
    {U : Set (FibrePoint f I)} (op : IsOpen U) (n : U.Nonempty) :
    ∃ p : FibreRow R T I, (p.block f).Nonempty ∧ p.block f ⊆ U ∧
      ∀ z ∈ p.block f, ∀ i j, i ≠ j → different x (z.slot i) (z.slot j) := by
  let E := {d : I × I // d.1 ≠ d.2}
  let D := {z : FibrePoint f PairSlots | different x (z.slot (.inl ())) (z.slot (.inr ()))}
  let V (d : E) := FibrePoint.pick f (twoAt d.property) ⁻¹' D
  have o (d : E) : IsOpen (V d) := (different_open f x).preimage (FibrePoint.pick_cont f _)
  have a (d : E) : ∀ᶠ z in residual (FibrePoint f I), z ∈ V d :=
    (tendsto_residual_of_isOpenMap (FibrePoint.pick_cont f (twoAt d.property))
      (FibrePoint.pick_open f _)) (residual_of_dense_open (different_open f x) (pair_dense f x c h))
  obtain ⟨z,hz,t⟩ := (dense_of_mem_residual (eventually_countable_forall.mpr a)).inter_open_nonempty
    _ op n
  obtain ⟨p,k,l⟩ := op.inter (isOpen_iInter_of_finite o) z ⟨hz,mem_iInter.mpr t⟩
  refine ⟨p,⟨_,k⟩,l.trans inter_subset_left,?_⟩
  intro y hy i j ne
  exact mem_iInter.mp (l hy).2 ⟨(i,j),ne⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
