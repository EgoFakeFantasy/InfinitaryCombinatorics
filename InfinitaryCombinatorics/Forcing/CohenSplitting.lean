import InfinitaryCombinatorics.Forcing.SplittingValues

/-! Cohen splitting and reaping. A fresh row splits an arbitrary infinite
subset name. One fresh row can serve a whole small list of names. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Cohen

variable {I : Type}

noncomputable def splitter (i : I) (n : ℕ) := row i n 0

theorem few_unsplit {v : ℕ → Algebra I} (hv : InfiniteName v) :
    {i | splits v (splitter i) ≠ ⊤}.Countable := by
  obtain ⟨U,c,h⟩ := off_support v
  apply c.mono
  intro i hi
  by_contra out
  have side (t : ℕ → Algebra I) (a : ℕ) (l : ∀ n, row i n a ≤ t n) :
      infiniteValue (fun n => v n ⊓ t n) = ⊤ := by
    refine infiniteValue_iff.mpr (fun k => top_unique ?_)
    apply Heyting.Regular.coe_le_coe.mp
    intro p _
    apply cone_le.mp
    refine cone_le_iSup_iff.mpr (fun q _ => ?_)
    obtain ⟨n,pos,kn,fresh⟩ := fresh_tail q i (hv.possiblePoints (cone_pos q)) k
    obtain ⟨r,rq,rn,ra⟩ := h i out n q pos n fresh a
    exact ⟨r,rq,n,le_iSup_of_le kn (le_inf rn (ra.trans (l n)))⟩
  apply hi
  exact top_unique (le_inf (side (splitter i) 0 (fun _ => le_rfl)).ge
    (side (fun n => (splitter i n)ᶜ) 1 (fun n =>
      le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr (exclusive (i,n) 1 0 one_ne_zero)))).ge)

theorem splitting (big : ℵ₁ ≤ #I) :
    DominatingValue InfiniteName (fun _ => True) (splits (B := Algebra I)) ℵ₁ :=
  StrongSplitting.splitting (splitter := splitter) (fun {_} => few_unsplit) big

theorem reaping (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I) :
    BoundingValue InfiniteName (fun _ => True) (splits (B := Algebra I)) #I :=
  StrongSplitting.reaping (splitter := splitter) (fun {_} => few_unsplit) big
    (count_sequences (size (aleph0_lt_aleph_one.le.trans big) pow) pow)

end Cohen


end InfinitaryCombinatorics.Forcing
