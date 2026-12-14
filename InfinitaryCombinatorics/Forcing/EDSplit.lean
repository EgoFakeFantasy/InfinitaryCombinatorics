import InfinitaryCombinatorics.Forcing.EDBlock

/-! Every ℵ₁-sized set of ED coordinates supplies simultaneous
splitters for countably many infinite names in the final extension. -/
namespace InfinitaryCombinatorics.Forcing.StemIteration
open Set Cardinal Invariants Invariants.Relational

namespace Presentation
variable {I : Type} [LinearOrder I] (C : Presentation I (· ≠ ·))

private theorem failed_split {i : I} {x : ℕ → C.Algebra}
    (bad : splits x (C.block i) ≠ ⊤) :
    ∃ (p : C.Poset) (k : ℕ) (side : Bool), ∀ t ≥ k,
      cone p ⊓ (x t ⊓ (if side then C.block i t else (C.block i t)ᶜ)) = ⊥ := by
  let Y (s : Bool) (t : ℕ) := x t ⊓ (if s then C.block i t else (C.block i t)ᶜ)
  have ex : ∃ s, ¬ InfiniteName (Y s) := by
    by_contra! good
    exact bad (top_unique (le_inf (infiniteValue_iff.mpr (good true)).ge
      (infiniteValue_iff.mpr (good false)).ge))
  obtain ⟨s,hs⟩ := ex
  unfold InfiniteName at hs
  push Not at hs
  obtain ⟨k,nz⟩ := hs
  obtain ⟨_,⟨p,rfl⟩,l⟩ := cone_dense.2 (⨆ t ≥ k, Y s t)ᶜ (by simpa using nz)
  refine ⟨p,k,s,fun t kt => ?_⟩
  exact disjoint_iff.mp (le_compl_iff_disjoint_right.mp (l.trans
    (compl_le_compl (le_iSup_of_le t (le_iSup_of_le kt le_rfl)))))

theorem split_coordinates {S : Set I} (size : #S = ℵ₁)
    {x : ℕ → ℕ → C.Algebra} (inf : ∀ j, InfiniteName (x j)) :
    ∃ i ∈ S, ∀ j, splits (x j) (C.block i) = ⊤ := by
  classical
  by_contra! bad
  let v (z : ℕ × ℕ) (t : ℕ) := ⨆ _ : z.2 ≤ t, x z.1 t
  refine C.diagonal size v (fun z => inf z.1 z.2) (fun i hi => ?_)
  obtain ⟨j,hj⟩ := bad i hi
  obtain ⟨p,k,side,h⟩ := C.failed_split hj
  obtain ⟨r,l,g⟩ := C.block_interval i p side
  refine ⟨r,(j,max k l),fun n => ?_⟩
  obtain ⟨q,qp,same,seg⟩ := g n
  refine ⟨q,same,fun t tn => ?_⟩
  by_contra nz
  unfold v at nz
  obtain ⟨kt,pos⟩ := positive_inf_join nz
  obtain ⟨a,b⟩ := max_le_iff.mp (show max k l ≤ t from kt)
  exact pos (bot_unique ((le_inf (inf_le_left.trans (cone_mono qp))
    (le_inf inf_le_right (inf_le_left.trans (seg t b tn)))).trans_eq (h t a)))

theorem coordinate_s {S : Set I} (size : #S = ℵ₁) :
    DominatingValue InfiniteName (fun _ => True) (splits (B := C.Algebra)) ℵ₁ ∧
    DominatingValue (fun x : ℕ → ℕ → C.Algebra => ∀ j, InfiniteName (x j))
      (fun _ => True) (fun x s => ⨅ j, splits (x j) s) ℵ₁ := by
  have small : #(C.block '' S) ≤ ℵ₁ := mk_image_le.trans_eq size
  refine ⟨⟨⟨_,small,fun _ _ => trivial,?_⟩,fun _ lt f _ => small_unsplit lt f⟩,
    ⟨_,small,fun _ _ => trivial,?_⟩,?_⟩
  · intro x hx
    obtain ⟨i,hi,all⟩ := C.split_coordinates size (x := fun _ => x) (fun _ => hx)
    exact top_unique (le_iSup_of_le (C.block i) (le_iSup_of_le (mem_image_of_mem _ hi) (all 0).ge))
  · intro x hx
    obtain ⟨i,hi,all⟩ := C.split_coordinates size hx
    exact top_unique (le_iSup_of_le (C.block i) (le_iSup_of_le (mem_image_of_mem _ hi)
      (le_iInf fun j => (all j).ge)))
  intro J lt f _
  obtain ⟨x,hx,miss⟩ := small_unsplit lt f
  exact ⟨fun _ => x,fun _ => hx,fun j => bot_unique ((iInf_le _ 0).trans_eq (miss j))⟩

end Presentation

end InfinitaryCombinatorics.Forcing.StemIteration
