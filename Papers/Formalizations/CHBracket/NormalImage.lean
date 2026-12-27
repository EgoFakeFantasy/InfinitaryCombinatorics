import Formalizations.CHBracket.HereditaryHost
import Formalizations.CHBracket.SkolemClosure

/-!
# A normal image of the given measure

Take a least nonconstant index function modulo the measure.
Functions strictly below it are constant on a large set. This
gives diagonal closure of its pushforward.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

structure FullFamily (κ : Cardinal.{0}) where
  F : Set (Set (Stage κ))
  many : ∀ (n : ℕ) (v : Fin n → Set (Stage κ)), (∀ i, v i ∈ F) → #(⋂ i, v i) = κ
  decides : ∀ A, A ∈ F ∨ Aᶜ ∈ F
  diagonal : ∀ v : Stage κ → Set (Stage κ), (∀ i, v i ∈ F) → {j | ∀ i < j, j ∈ v i} ∈ F

namespace FullFamily
variable (m : MeasureAt κ)

def lower (f g : Stage κ → Stage κ) := ∀ᶠ i in m.U, f i < g i

theorem wf : WellFounded (lower m) := by
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  constructor
  rintro ⟨f,h⟩
  obtain ⟨i,t⟩ := (m.all_countable (P := fun n i => f (n+1) i < f n i) h).exists
  exact (wellFounded_iff_isEmpty_descending_chain.mp (wellFounded_lt (α := Stage κ))).elim
    ⟨fun n => f n i,t⟩

def varying (f : Stage κ → Stage κ) := ∀ a, ¬ ∀ᶠ i in m.U, f i = a

theorem above {f} (d : varying m f) (a : Stage κ) : ∀ᶠ i in m.U, a < f i := by
  rcases m.dichotomy (fun i => f i < a) with u|u
  · obtain ⟨b,w⟩ := m.one (P := fun b : Iio a => fun i => f i = b.val)
      (MeasureAt.initial a) (u.mono fun i e => ⟨⟨_,e⟩,rfl⟩)
    exact (d b.val w).elim
  have t := (m.dichotomy (fun i => f i = a)).resolve_left (d a)
  exact (u.and t).mono fun i h => lt_of_le_of_ne (le_of_not_gt h.1) (Ne.symm h.2)

theorem least : ∃ f, varying m f ∧ ∀ g, lower m g f → ∃ a, ∀ᶠ i in m.U, g i = a := by
  have e : {f | varying m f}.Nonempty := by
    refine ⟨id,fun a t => ?_⟩
    obtain ⟨_,u,v⟩ := ((m.free a).and t).exists
    exact u v
  obtain ⟨f,h,l⟩ := (wf m).has_min _ e
  exact ⟨f,h,fun g u => Classical.byContradiction fun b =>
    l g (fun a t => b ⟨a,t⟩) u⟩

include m in
theorem exists_full : Nonempty (FullFamily κ) := by
  obtain ⟨f,h,u⟩ := least m
  let F := {A : Set (Stage κ) | ∀ᶠ i in m.U, f i ∈ A}
  refine ⟨⟨F,?_,fun A => m.dichotomy fun i => f i ∈ A,?_⟩⟩
  · intro n v t
    have p := m.all_countable (P := fun k i => f i ∈ v k) t
    refine le_antisymm (mk_set_le _ |>.trans_eq (mk_ord_toType _)) (le_of_not_gt fun b => ?_)
    obtain ⟨a,l⟩ := boundStage m.regular b (fun j : ↥(⋂ i, v i) => j.val)
    obtain ⟨i,g,q⟩ := (p.and (above m h a)).exists
    exact q.not_ge (l ⟨_,mem_iInter.mpr g⟩).le
  intro v t
  rcases m.dichotomy (fun i => ∀ j < f i, f i ∈ v j) with p|p
  · exact p
  have a (i) : ∃ j, ¬ (∀ b < f i, f i ∈ v b) → j < f i ∧ f i ∉ v j := by
    by_cases e : ∀ b < f i, f i ∈ v b
    · exact ⟨i,fun q => (q e).elim⟩
    push Not at e
    exact ⟨e.choose,fun _ => e.choose_spec⟩
  choose g b using a
  have r := p.mono b
  obtain ⟨j,z⟩ := u g (r.mono fun _ w => w.1)
  obtain ⟨i,⟨⟨_,bad⟩,d⟩,good⟩ := ((r.and z).and
    (show ∀ᶠ i in m.U, f i ∈ v j from t j)).exists
  exact (bad (d.symm ▸ good)).elim

end FullFamily

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
