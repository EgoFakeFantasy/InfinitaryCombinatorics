import InfinitaryCombinatorics.Forcing.CohenBounds
import InfinitaryCombinatorics.Forcing.SplitNames

/-! Splitting and reaping values from an uncountable family which
splits every infinite name on all but countably many rows. Only the
upper bound for reaping needs an estimate on the number of names. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {I B : Type} [CompleteBooleanAlgebra B]

def StrongSplitting (splitter : I → ℕ → B) :=
  ∀ ⦃v : ℕ → B⦄, InfiniteName v → {i | splits v (splitter i) ≠ ⊤}.Countable

variable {splitter : I → ℕ → B}

theorem StrongSplitting.splitting (h : StrongSplitting splitter) (big : ℵ₁ ≤ #I) :
    DominatingValue InfiniteName (fun _ => True) (splits (B := B)) ℵ₁ := by
  obtain ⟨S,size,miss⟩ := Cohen.one_outside big
  refine ⟨⟨splitter '' S,mk_image_le.trans size,fun _ _ => trivial,?_⟩,
    fun _ small f _ => small_unsplit small f⟩
  intro v hv
  obtain ⟨i,hi,out⟩ := miss _ (h hv)
  have eq : splits v (splitter i) = ⊤ := Classical.byContradiction out
  exact top_unique (le_iSup_of_le (splitter i)
    (le_iSup_of_le (mem_image_of_mem splitter hi) eq.ge))

/-- The same family simultaneously splits each countable list of
infinite names. The list itself can be new. -/
theorem StrongSplitting.omega_splitting (h : StrongSplitting splitter) (big : ℵ₁ ≤ #I) :
    DominatingValue (fun v : ℕ → ℕ → B => ∀ n, InfiniteName (v n)) (fun _ => True)
      (fun v s => ⨅ n, splits (v n) s) ℵ₁ := by
  obtain ⟨S,size,miss⟩ := Cohen.one_outside big
  refine ⟨⟨splitter '' S,mk_image_le.trans size,fun _ _ => trivial,?_⟩,?_⟩
  · intro v hv
    obtain ⟨i,hi,out⟩ := miss _ (countable_iUnion fun n => h (hv n))
    refine top_unique (le_iSup_of_le (splitter i)
      (le_iSup_of_le (mem_image_of_mem splitter hi) (le_iInf fun n => ?_)))
    have eq : splits (v n) (splitter i) = ⊤ := Classical.byContradiction fun e =>
      out (mem_iUnion.mpr ⟨n,e⟩)
    exact eq.ge
  intro J small f _
  obtain ⟨v,hv,miss⟩ := small_unsplit small f
  exact ⟨fun _ => v,fun _ => hv,fun j => bot_unique ((iInf_le _ 0).trans_eq (miss j))⟩

theorem StrongSplitting.reaping (h : StrongSplitting splitter) (big : ℵ₁ ≤ #I)
    (cnt : #(ℕ → B) ≤ #I) :
    BoundingValue InfiniteName (fun _ => True) (splits (B := B)) #I := by
  refine ⟨⟨{v | InfiniteName v},(mk_set_le _).trans cnt,fun _ h => h,?_⟩,?_⟩
  · intro s _
    obtain ⟨v,hv,h⟩ := unsplit_diagonal (fun _ => s)
    exact bot_unique ((iInf_le_of_le v (iInf_le _ hv)).trans_eq (h 0))
  intro J small f hf
  obtain ⟨i,hi⟩ := Cohen.outside big small _ (fun j => h (hf j))
  exact ⟨splitter i,trivial,fun j => Classical.byContradiction (hi j)⟩


end InfinitaryCombinatorics.Forcing
