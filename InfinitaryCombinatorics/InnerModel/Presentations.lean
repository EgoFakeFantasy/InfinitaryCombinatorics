import InfinitaryCombinatorics.InnerModel.SmallFamilies

/-! # Small indices for arbitrary sets of the graph universe -/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project

open Set Cardinal YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
universe u


namespace Presents

theorem exists_index (A : V.{u}.Domain) : ∃ X : Type u, Nonempty (Presents X A) := by
  obtain ⟨k, ck, F, inj, onto⟩ := ZFC.cardinal_rep_l (pairs zf) sg_project_zfc A
  obtain ⟨κ, rfl⟩ := initial ck
  let e := Presents.ordinal κ.ord
  choose f mem edge using fun i => inj.1.2.2 _ (e.point i)
  refine ⟨κ.ord.ToType, ⟨⟨f, ?_, ?_⟩⟩⟩
  · intro i j eq
    exact e.inj (inj.2 _ _ _ (edge i) (eq.symm ▸ edge j))
  intro x
  constructor
  · intro m
    obtain ⟨a, am, ax⟩ := onto x m
    obtain ⟨i, rfl⟩ := (e.mem _).mp am
    exact ⟨i, inj.1.1.2 _ _ _ ax (edge i)⟩
  rintro ⟨i, rfl⟩
  exact mem i

theorem exists_ordinal (X : Type u) : Nonempty (Presents X (ordinals.val (#X).ord)) := by
  obtain ⟨e⟩ := Cardinal.eq.mp (mk_ord_toType #X)
  let a := Presents.ordinal (#X).ord
  refine ⟨⟨fun i => a.code (e.symm i), a.inj.comp e.symm.injective, ?_⟩⟩
  intro z
  rw [a.mem]
  exact ⟨fun ⟨i, m⟩ => ⟨e i, by simpa using m⟩, fun ⟨i, m⟩ => ⟨e.symm i, m⟩⟩

end Presents

end InfinitaryCombinatorics.DoddJensen
