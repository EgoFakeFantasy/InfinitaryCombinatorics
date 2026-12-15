import InfinitaryCombinatorics.Forcing.Refinement
import InfinitaryCombinatorics.Forcing.Names
import Mathlib.Order.Hom.CompleteLattice

/-! Projection to a complete Boolean subalgebra. The projection of a
partition covers one but need not itself be disjoint. Well-order the
alternatives and take the first available one. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {A B X : Type u} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]

noncomputable def project (e : CompleteLatticeHom A B) (b : B) :=
  ⨅ a : A, ⨅ _ : b ≤ e a, a

variable (e : CompleteLatticeHom A B)

theorem le_map_project (b : B) : b ≤ e (project e b) := by
  rw [project,map_iInf₂]
  exact le_iInf fun _ => le_iInf fun h => h

theorem project_le {a : A} {b : B} : project e b ≤ a ↔ b ≤ e a :=
  ⟨fun h => (le_map_project e _).trans (OrderHomClass.mono e h),
   fun h => iInf_le_of_le a (iInf_le _ h)⟩

theorem project_inf_eq_bot {a : A} {b : B} : a ⊓ project e b = ⊥ ↔ e a ⊓ b = ⊥ := by
  rw [← disjoint_iff,← le_compl_iff_disjoint_left,project_le,map_compl',
    le_compl_iff_disjoint_left,disjoint_iff]

theorem project_map (inj : Function.Injective e) (a : A) : project e (e a) = a := by
  have l := (project_le e).mpr (le_refl (e a))
  exact inj (le_antisymm (OrderHomClass.mono e l) (le_map_project e _))

theorem project_comp {C : Type u} [CompleteBooleanAlgebra C]
    (d : CompleteLatticeHom B C) (c : C) :
    project (d.comp e) c = project e (project d c) := by
  apply le_antisymm
  · exact (project_le _).mpr ((le_map_project d _).trans (OrderHomClass.mono d (le_map_project e _)))
  exact (project_le e).mpr ((project_le d).mpr (le_map_project (d.comp e) _))

variable {D : ℕ → Type u}

theorem PartitionName.approximate {v : ∀ n, D n → B} (inj : Function.Injective e)
    (h : PartitionName v) : ∃ w : ∀ n, D n → A, PartitionName w ∧
      ∀ n a, w n a ≤ project e (v n a) := by
  have total (n) : (⨆ a, project e (v n a)) = ⊤ := by
    apply inj
    rw [map_top,map_iSup]
    exact top_unique ((h.1 n).ge.trans (iSup_mono fun _ => le_map_project _ _))
  choose w l u dis using fun n => refine_cover _ (total n)
  exact ⟨w,⟨u,dis⟩,l⟩


end InfinitaryCombinatorics.Forcing
