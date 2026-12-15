import InfinitaryCombinatorics.MAD.SacksTraceKB
import InfinitaryCombinatorics.Invariants.Category
import InfinitaryCombinatorics.MAD.Bookkeeping
import InfinitaryCombinatorics.MAD.Katetov

/-!
# A Cantor cube avoiding fewer than cov(𝓜) meagre sets

For the category hypothesis in Brendle–Yatabe, Theorem 3.4.1. Two
parameter bits per output coordinate allow either a fixed digit or
a copy of a free input digit. The second option occurs for every input
coordinate outside one meagre exception; the first can enforce any
of the moving patterns of the category basis.
-/

namespace InfinitaryCombinatorics.Forcing.Sacks

open Set SetIdeal Cardinal Invariants Invariants.Cichon TopologicalSpace

def cube (y x : Space) (i : ℕ) : Bool :=
  if y (2*i) then x (Nat.unpair i).1 else y (2*i+1)

theorem cube_continuous (y : Space) : Continuous (cube y) := by
  apply continuous_pi
  intro i
  by_cases h : y (2*i) = true
  · simp only [cube,if_pos h]
    exact continuous_apply _
  simp only [cube,if_neg h]
  exact continuous_const

theorem cube_fail_small : IsMeagre {y : Space | ¬ Function.Injective (cube y)} := by
  let p : Pattern := fun _ _ => true
  let f (j n : ℕ) := 2 * Nat.pair j n
  apply IsMeagre.mono _ (isMeagre_iUnion (fun j => show IsMeagre (avoid p (f j)) from
    avoid_small p (f j)))
  intro y bad
  by_contra out
  apply bad
  intro x z eq
  funext j
  have bit : ∃ n : ℕ, y (2 * Nat.pair j n) = true := by
    by_contra! never
    refine out (mem_iUnion.mpr ⟨j,0,fun n _ h => never n ?_⟩)
    have l := Nat.right_le_pair j n
    exact h _ (show n ≤ 2 * Nat.pair j n by omega) le_rfl
  obtain ⟨n,h⟩ := bit
  simpa only [cube,h,if_true,Nat.unpair_pair] using congrFun eq (Nat.pair j n)

/-- The exceptional set concerns *some* input, not a prescribed
fixed branch. Avoidance is uniform in the whole Cantor cube. -/
theorem cube_bad_small {s : Set Space} (hs : IsMeagre s) :
    IsMeagre {y : Space | ∃ x : Space, cube y x ∈ s} := by
  obtain ⟨p,f,l⟩ := category_basis hs
  let q : Pattern := fun n i => if i % 2 = 0 then false else p n (i/2)
  let g := fun n => 2 * f n + 1
  apply IsMeagre.mono _ (show IsMeagre (avoid q g) from avoid_small _ _)
  rintro y ⟨x,hx⟩
  obtain ⟨N,h⟩ := l hx
  refine ⟨N,fun n hn hit => h n hn (fun i a b => ?_)⟩
  have l₀ := hit (2*i) (by omega) (by unfold g; omega)
  have l₁ := hit (2*i+1) (by omega) (by unfold g; omega)
  have fix : y (2*i) = false := by
    rw [l₀]
    dsimp [q]
    rw [if_pos (by omega)]
  have val : y (2*i+1) = p n i := by
    rw [l₁]
    dsimp [q]
    rw [if_neg (by omega),show (2*i+1)/2 = i by omega]
  simp [cube,fix,val]

theorem cube_outside {ι : Type} [Nonempty ι] (s : ι → Set Space)
    (small : ∀ i, IsMeagre (s i)) (size : #ι < covering category) :
    ∃ y : Space, Function.Injective (cube y) ∧ ∀ i x, cube y x ∉ s i := by
  classical
  let F := fun i => {y : Space | ¬ Function.Injective (cube y)} ∪
    {y : Space | ∃ x : Space, cube y x ∈ s i}
  have miss : ¬ Cover category (range F) :=
    fun h => size.not_ge ((minimumSize_le h).trans mk_range_le)
  have smallF : SmallFamily category (range F) := by
    rintro _ ⟨i,rfl⟩
    exact cube_fail_small.union (cube_bad_small (small i))
  obtain ⟨y,_,hy⟩ := not_subset.mp (show ¬ Set.univ ⊆ ⋃₀ (range F) from
    fun h => miss ⟨smallF,Subset.antisymm (subset_univ _) h⟩)
  have out (i : ι) : y ∉ F i := fun h => hy ⟨_,mem_range_self i,h⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨y,by_contra fun h => out i (.inl h),fun j x h => out j (.inr ⟨x,h⟩)⟩

end InfinitaryCombinatorics.Forcing.Sacks
