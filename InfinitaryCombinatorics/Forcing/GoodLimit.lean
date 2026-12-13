import InfinitaryCombinatorics.Forcing.Projection
import InfinitaryCombinatorics.Forcing.Preservation

/-! Preservation of goodness at dense unions of complete subalgebras.
A short cofinal subsystem supplies a small collection of approximations.
For longer systems the chain condition bounds the support of the name. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {X B : Type u} [CompleteBooleanAlgebra B] {D : ℕ → Type u}
  {θ : Cardinal.{u}} {T : ℕ → X → ∀ n, D n → Prop}

def RowsGood (T : ℕ → X → ∀ n, D n → Prop) (θ : Cardinal.{u}) (B : Type u)
    [CompleteBooleanAlgebra B] : Prop :=
  ∀ v : ∀ n, D n → B, PartitionName v → GoodAt (ByRows T) θ (rowsValue T v)

theorem RowsGood.of_dense [Nontrivial B] {P : Set B} (d : DenseBasis P) (small : #P < θ) :
    RowsGood T θ B := fun _ h => d.good_rows small T h

variable {A : Type u} [CompleteBooleanAlgebra A] {v : ∀ n, D n → B}
  {w : ∀ n, D n → A} {e : CompleteLatticeHom A B}

/-- One approximation works for every ground challenge and every clause. -/
theorem approximate_clause (hv : PartitionName v) (hw : PartitionName w)
    (l : ∀ n a, w n a ≤ project e (v n a))
    {x : X} {p : A} {k : ℕ} (hit : e p ≤ ⨅ n, event (v n) (T k x n)) :
    p ≤ rowsValue T w x := by
  refine le_iSup_of_le k (le_iInf fun n => ?_)
  have total : p ≤ ⨆ a, w n a := le_top.trans (hw.1 n).ge
  calc
    p = p ⊓ (⨆ a, w n a) := (inf_eq_left.mpr total).symm
    _ ≤ _ := by
      rw [inf_iSup_eq]
      refine iSup_le fun a => ?_
      by_cases nz : p ⊓ w n a = ⊥
      · exact nz.le.trans bot_le
      have pos : e p ⊓ v n a ≠ ⊥ := fun eq =>
        nz (bot_unique ((inf_le_inf_left _ (l n a)).trans_eq ((project_inf_eq_bot e).mpr eq)))
      exact le_iSup_of_le a (le_iSup_of_le (event_of_compatible hv pos
        (hit.trans (iInf_le _ n))) inf_le_right)

variable {J : Type u} {S : J → Type u} [∀ j, CompleteBooleanAlgebra (S j)]
  {inc : ∀ j, CompleteLatticeHom (S j) B}

def DenseStages (inc : ∀ j, CompleteLatticeHom (S j) B) : Prop :=
  ∀ b, b ≠ ⊥ → ∃ j, ∃ a, inc j a ≠ ⊥ ∧ inc j a ≤ b

theorem RowsGood.short_limit [Nonempty J] (reg : θ.IsRegular) (small : #J < θ)
    (inj : ∀ j, Function.Injective (inc j)) (dense : DenseStages inc)
    (good : ∀ j, RowsGood T θ (S j)) : RowsGood T θ B := by
  intro v hv
  choose w hw l using fun j => hv.approximate (inc j) (inj j)
  choose H ne size cap using fun j => good j (w j) (hw j)
  obtain ⟨i⟩ := ‹Nonempty J›
  refine ⟨⋃ j, H j,(ne i).mono (subset_iUnion _ i),
    (card_iUnion_lt_iff_forall_of_isRegular reg small).mpr size,fun x hx => ?_⟩
  refine iSup_eq_bot.mpr (fun k => ?_)
  by_contra pos
  obtain ⟨j,a,nz,hit⟩ := dense _ pos
  have low : a ≤ rowsValue T (w j) x := approximate_clause hv (hw j) (l j) hit
  have eq := cap j x (fun y hy => hx y (mem_iUnion_of_mem j hy))
  exact nz ((congrArg (inc j) (bot_unique (low.trans_eq eq))).trans (map_bot _))


end InfinitaryCombinatorics.Forcing
