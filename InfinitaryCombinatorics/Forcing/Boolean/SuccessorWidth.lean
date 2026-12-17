import InfinitaryCombinatorics.Forcing.Boolean.SlalomMinima

/-! A parameter-free choice of width for the closed sentences. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate NextWidth_d / nextWidth_m (w h n) in M using I :=
  ⟪∃ k ∈ w, Formula.satisfies_orderedPairMem_iff(n,k,h) ∧ Formula.satisfies_isSuccessor_iff(k,n)⟫

set_predicate SuccessorWidth_d / successorWidth_m (w h) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(h,w,w) ∧ ∀ n ∈ w, nextWidth_sat_l(w,h,n)⟫

end

theorem Point.successor_width (U : Point B) :
    SuccessorWidth_d U.pairs (U.proj naturals) (U.proj (width Nat.succ)) := by
  refine ⟨U.graph_function (check_partition _),?_⟩
  let p (x : Name B) := value ((args (width Nat.succ) x).push naturals)
    (nextWidth_m (.bound 0) (.bound 1) (.bound 2))
  let R := fun (V : Point B) => NextWidth_d V.pairs (V.proj naturals) (V.proj (width Nat.succ))
  have read (x : Name B) : Reads (p x) (fun V => R V (V.proj x)) := by
    intro V
    unfold p
    rw [← V.truth,nextWidth_sat_l V.pairs]
    rfl
  apply (Reads.allOf num (p := p) (R := R) read U).mp
  exact U.mono U.top (le_iInf fun n => le_of_points fun V _ =>
    (read _ V).mpr ⟨_,V.num_mem _,V.width_entry Nat.succ n,V.succ_name (num n)⟩)

theorem successor_grows : ∀ i, ∃ k, ∀ n ≥ k, i < Nat.succ n :=
  fun i => ⟨i,fun _ le => Nat.lt_succ_of_le le⟩

theorem successor_positive : {n | 0 < Nat.succ n}.Infinite := by simpa using (Set.infinite_univ : (Set.univ : Set ℕ).Infinite)

end InfinitaryCombinatorics.Forcing.Boolean
