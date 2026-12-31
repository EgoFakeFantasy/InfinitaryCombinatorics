import Formalizations.CHBracket.CollapseStep
import Formalizations.CHBracket.SegmentReading

/-!
# Ground support for a name of a countable partial function

First read a name for an enumeration and take the union of its finite
ranges. Then read the values on the resulting countable list. The
chosen value at an unassigned position can be arbitrary.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}
  {H : Type} [Preorder H] {Y : Type}
open Plan

namespace Segment
variable (G : Segment D s H) {p q r : H} {x y : A Λ} {b c : Completion H}

omit [LinearOrder Λ] in
theorem flat_finite {f : A Λ → Y} (h : Flat f) : (range f).Finite := by
  let : TopologicalSpace Y := ⊥
  let : DiscreteTopology Y := ⟨rfl⟩
  have c : Continuous f := continuous_iff_continuousAt.mpr fun x =>
    (continuousAt_const (y := f x) (x := x)).congr ((h x).mono fun _ e => e.symm)
  exact (isCompact_range c).finite_of_discrete

theorem avoid_or {d : Completion H} (h : ∀ x, G.At p x d ∨ G.At p x bᶜ) :
    cone p ⊓ b ≤ d := by
  have le : cone p ≤ d ⊔ bᶜ :=
    (G.everywhere _ _).mpr fun x => (h x).elim (fun a => a.mono le_sup_left)
      (fun a => a.mono le_sup_right)
  exact (inf_le_inf_right b le).trans (by simp [inf_sup_right])

variable [WellFoundedLT Λ] [OrderBot Λ] {I : Type}

include G in
theorem ground_domain (r : CollapseStep H I Y) :
    ∃ q ≤ r.base, ∃ S : Set I, S.Countable ∧ ∀ i ∉ S, ∀ y, cone q ⊓ r.value i y = ⊥ := by
  obtain ⟨v,hv,k⟩ := r.countable
  obtain ⟨q,l,F,h⟩ := G.read r.base v (fun n => le_top.trans_eq (hv.1 n).symm)
  let S : Set I := ⋃ n, some ⁻¹' range (F n)
  have sm : S.Countable := countable_iUnion fun n =>
    (flat_finite (h n).1).countable.preimage (Option.some_injective I)
  refine ⟨q,l,S,sm,fun i ne y => ?_⟩
  have miss (n) : cone q ≤ (v n (some i))ᶜ := by
    refine (G.everywhere _ _).mpr fun x => ((h n).2.2 x).mono ?_
    have no : F n x ≠ some i := fun e => ne (mem_iUnion.mpr ⟨n,x,e⟩)
    exact le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr (hv.2 n _ _ no))
  refine bot_unique ((inf_le_inf_left _ (k i y)).trans ?_)
  rw [inf_iSup_eq]
  exact iSup_le fun n => (inf_le_inf_right _ (miss n)).trans compl_inf_eq_bot.le

theorem ground_values [Inhabited Y] (r : CollapseStep H I Y) {S : Set I} (ct : S.Countable)
    (q : H) : ∃ w ≤ q, ∃ F : I → A Λ → Y, ∀ i, Flat (F i) ∧ EarlyAt s (F i) ∧
      (i ∈ S → ∀ x y, F i x ≠ y → G.At w x (r.value i y)ᶜ) := by
  let v (i : S) (y : Y) := r.value i.val y ⊔ (⨆ z, r.value i.val z)ᶜ
  have cover (i : S) : cone q ≤ ⨆ y, v i y := by
    have a : (⨆ y, r.value i.val y) ⊔ (⨆ y, r.value i.val y)ᶜ ≤ ⨆ y, v i y :=
      sup_le (iSup_mono fun _ => le_sup_left) (le_iSup_of_le default le_sup_right)
    exact le_top.trans (sup_compl_eq_top.symm.le.trans a)
  have : Countable S := ct.to_subtype
  obtain ⟨w,l,f,h⟩ := G.read q v cover
  let F (i : I) : A Λ → Y := if hi : i ∈ S then f ⟨i,hi⟩ else fun _ => default
  refine ⟨w,l,F,fun i => ?_⟩
  by_cases hi : i ∈ S
  · let j : S := ⟨i,hi⟩
    rw [show F i = f j from dite_eq_left hi]
    refine ⟨(h j).1,(h j).2.1,fun _ x y ne => ((h j).2.2 x).mono (sup_le ?_ ?_)⟩
    · exact le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr (r.unique _ _ _ ne))
    · exact compl_le_compl (le_iSup _ _)
  rw [show F i = (fun _ => default) from dite_eq_right hi]
  exact ⟨flat_const _,fun _ _ _ => rfl,fun e => (hi e).elim⟩

end Segment

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
