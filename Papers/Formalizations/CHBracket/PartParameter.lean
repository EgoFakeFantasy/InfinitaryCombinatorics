import Formalizations.CHBracket.FamilyMeasure
import Formalizations.CHBracket.LocalMeasures

/-!
# A single parameter fixed by the collapse

Encode a transitive cover by a surjection from κ. Elementarity puts
each value of that surjection in the submodel. Well-founded induction
then fixes the cover and in particular the desired parameter.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

open Reflection

def graphOn (f : Stage κ → Z) : Z :=
  ZFSet.range fun i => ZFSet.pair (idx i) (f i)

theorem graphOn_iff {f : Stage κ → Z} {i : Stage κ} {y : Z} :
    (idx i).pair y ∈ graphOn f ↔ f i = y := by
  rw [graphOn,ZFSet.mem_range]
  simp only [ZFSet.pair_inj,idx_inj.eq_iff,exists_eq_left]

theorem Part.Indexed.values {V : World} {M : Part V} (s : M.Indexed κ)
    {f : Stage κ → Z} (m : graphOn f ∈ M.X) (i : Stage κ) : f i ∈ M.X := by
  let p : Test 2 := .ex (.edge 2 1 0)
  have g : ∃ y ∈ V.U, (M.inv (idx i)).pair y ∈ M.inv (M.col (graphOn f)) := by
    rw [s.image_index,M.inv_col m]
    have t := (graphOn_iff (f := f) (i := i)).mpr rfl
    exact ⟨_,(World.components (M.subset m) t).2,t⟩
  obtain ⟨y,hy,e⟩ := (M.uncollapse.iff p ![idx i,M.col (graphOn f)]
    (by intro j;fin_cases j <;> [exact World.down s.contains (entry i);exact M.hit m])).mpr g
  have b : (M.inv (idx i)).pair (M.inv y) ∈ M.inv (M.col (graphOn f)) :=
    (M.uncollapse.edge (World.down s.contains (entry i)) hy (M.hit m)).mp e
  rw [s.image_index,M.inv_col m] at b
  rw [graphOn_iff.mp b]
  exact M.inv_mem hy

theorem Part.fixes {V : World} {M : Part V} {s : Set Z}
    (sub : ∀ z ∈ s, z ∈ M.X) (trans : ∀ x ∈ s, ∀ y ∈ x, y ∈ s) {x} (a : x ∈ s) :
    M.col x = x := by
  induction x using ZFSet.mem_wf.induction with
  | h x ih =>
    exact M.fixed fun y m => ⟨sub _ (trans _ a _ m),ih _ m (trans _ a _ m)⟩

theorem parameter (u : ℵ₀ < κ) {a} (h : Light κ a) :
    ∃ t : Z, Light κ t ∧
      ∀ {V : World} (M : Part V), M.Indexed κ → t ∈ M.X → a ∈ M.W.U := by
  obtain ⟨s,l,m,trans⟩ := h
  have : Nonempty ↥s := ⟨⟨_,m⟩⟩
  have card : #(ULift.{1} (Stage κ)) = lift.{1} κ := by rw [mk_uLift,Stage,mk_ord_toType]
  obtain ⟨b⟩ := l.trans_eq card.symm
  let d := b.trans Equiv.ulift.toEmbedding
  let f := Function.invFun d
  have onto : Function.Surjective f := (Function.leftInverse_invFun d.injective).surjective
  let g := fun i : Stage κ => (f i).val
  have p (i) : Light κ (g i) := ⟨s,l,(f i).property,trans⟩
  have t : Light κ (graphOn g) := light_sequence u.le (mk_ord_toType κ).le fun i =>
    ((light_k u.le).down (entry i)).pair u.le (p i)
  refine ⟨_,t,fun M r e => ?_⟩
  have inside : ∀ z ∈ s, z ∈ M.X := by
    intro z hz
    obtain ⟨i,eq⟩ := onto ⟨z,hz⟩
    have w := r.values e i
    exact (show g i = z from congrArg Subtype.val eq) ▸ w
  exact M.internal (inside _ m) (Part.fixes inside trans m)

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
