import Formalizations.CHBracket.PartWorld
import Formalizations.CHBracket.CountableWorld

/-!
# Parameters and countable sequences survive the collapse

The initial ordinal and its elements are fixed. Ordered pairs are
preserved, so the graph of a countable sequence collapses to the
graph of its collapsed values.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

namespace Part
variable {V : World} {M : Part V}

structure Indexed (M : Part V) (κ : Cardinal.{0}) : Prop where
  base : K κ ∈ M.X
  elements : ∀ i : Stage κ, idx i ∈ M.X

def closed (M : Part V) : Prop :=
  ∀ f : ℕ → Z, (∀ n, f n ∈ M.X) →
    ZFSet.range (fun n : ℕ => ZFSet.pair (Ordinal.toZFSet n) (f n)) ∈ M.X

theorem pair {x y} (a : x ∈ M.X) (b : y ∈ M.X) :
    ZFSet.pair x y ∈ M.X ∧ M.col (ZFSet.pair x y) = ZFSet.pair (M.col x) (M.col y) := by
  have t := M.W.pair (M.hit a) (M.hit b)
  have eq : M.inv ((M.col x).pair (M.col y)) = (M.inv (M.col x)).pair (M.inv (M.col y)) :=
    (M.uncollapse.iff (.pair 0 1 2) ![(M.col x).pair (M.col y),M.col x,M.col y]
      (by intro k;fin_cases k <;> [exact t;exact M.hit a;exact M.hit b])).mp rfl
  rw [M.inv_col a,M.inv_col b] at eq
  rw [← eq]
  exact ⟨M.inv_mem t,M.col_inv t⟩

theorem col_range {I : Type} {f : I → Z} (a : ∀ i, f i ∈ M.X) :
    M.col (ZFSet.range f) = ZFSet.range (M.col ∘ f) := by
  apply ZFSet.ext
  intro z
  rw [M.predecessor,ZFSet.mem_range]
  constructor
  · rintro ⟨y,_,e,rfl⟩
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp e
    exact ⟨i,rfl⟩
  rintro ⟨i,rfl⟩
  exact ⟨_,a i,ZFSet.mem_range.mpr ⟨i,rfl⟩,rfl⟩

namespace Indexed
variable (s : M.Indexed κ)
include s

theorem index (i : Stage κ) : M.col (idx i) = idx i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    apply M.fixed
    intro y hy
    obtain ⟨j,rfl⟩ := below.mp hy
    exact ⟨s.elements _,ih j.val j.property⟩

theorem fixedK {x} (a : x ⊆ K κ) : M.col x = x := by
  apply M.fixed
  intro y hy
  obtain ⟨i,rfl⟩ := entries.mp (a hy)
  exact ⟨s.elements i,s.index i⟩

theorem contains : K κ ∈ M.W.U := M.internal s.base (s.fixedK Subset.rfl)

theorem image_index (i : Stage κ) : M.inv (idx i) = idx i := by
  exact (congrArg M.inv (s.index i).symm).trans (M.inv_col (s.elements i))

theorem imageK : M.inv (K κ) = K κ :=
  (congrArg M.inv (s.fixedK Subset.rfl).symm).trans (M.inv_col s.base)

theorem natural (u : ℵ₀ < κ) (n : ℕ) :
    Ordinal.toZFSet n ∈ M.X ∧ M.col (Ordinal.toZFSet n) = Ordinal.toZFSet n := by
  have m : Ordinal.toZFSet n ∈ K κ := Ordinal.toZFSet_mem_toZFSet_iff.mpr
    ((Ordinal.natCast_lt_omega0 n).trans_le (omega0_le_ord.mpr u.le))
  obtain ⟨i,e⟩ := entries.mp m
  rw [← e]
  exact ⟨s.elements i,s.index i⟩

theorem omegaClosed (u : ℵ₀ < κ) (c : M.closed) : M.W.omegaClosed := by
  intro f h
  let g (n : ℕ) := M.inv (f n)
  let F (n : ℕ) := ZFSet.pair (Ordinal.toZFSet n) (g n)
  have e (n) := pair (s.natural u n).1 (M.inv_mem (h n))
  have t := M.hit (c g (fun n => M.inv_mem (h n)))
  have eq : M.col ∘ F = fun n : ℕ => ZFSet.pair (Ordinal.toZFSet n) (f n) := by
    funext n
    dsimp only [Function.comp_apply,F,g]
    rw [(e n).2,(s.natural u n).2,M.col_inv (h n)]
  rw [← eq,← col_range (f := F) (fun n => (e n).1)]
  exact t

end Indexed
end Part

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
