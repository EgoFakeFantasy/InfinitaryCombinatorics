import InfinitaryCombinatorics.Principles.MorassTwo.Stages

/-! # Ordered direct limits along a path of upper levels

The chosen level at each stage lies strictly below its endpoint.
All upper maps following the path commute with the row embeddings.
Every point of the limit has an old representative.
-/

noncomputable section
namespace InfinitaryCombinatorics.MorassTwo.Stages
open Set
universe u
variable {X Y A W : Type u} [LinearOrder X] [LinearOrder Y] [LinearOrder A] [LinearOrder W]
variable {M : MorassDiagram X Y}

structure LevelPath (S : Stages M A) (τ : A → X) : Prop where
  below : ∀ i, τ i < S.θ i
  lift : ∀ ⦃i j⦄, i < j → ∃ f ∈ S.F i j, f.level (τ i) = τ j

structure VerticalRow (S : Stages M A) (τ : A → X) (W : Type u) [LinearOrder W] where
  path : S.LevelPath τ
  val : ∀ i, M.L (τ i) → W
  strict : ∀ i, StrictMono (val i)
  full : ∀ z, ∃ i a, val i a = z
  coherent : ∀ ⦃i j⦄ {f}, i < j → f ∈ S.F i j → f.level (τ i) = τ j →
    ∀ (a : M.L (τ i)) (b : M.L (τ j)),
      (f.point ⟨τ i,a.val,a.property⟩).val = b.val → val i a = val j b

namespace VerticalRow
variable {S : Stages M A} {τ : A → X} (R : S.VerticalRow τ W)
variable {i j : A}

theorem move (ij : i < j) (a : M.L (τ i)) :
    ∃ b, R.val i a = R.val j b := by
  obtain ⟨f,m,l⟩ := R.path.lift ij
  let p : Point M := ⟨τ i,a.val,a.property⟩
  have lev : (f.point p).level = τ j := (f.point_level p (R.path.below i).le).trans l
  exact ⟨⟨_,lev ▸ (f.point p).mem⟩,R.coherent ij m l a _ rfl⟩

theorem same_stage [NoMaxOrder A] (x y : W) :
    ∃ k a b, R.val k a = x ∧ R.val k b = y := by
  obtain ⟨i,a,rfl⟩ := R.full x
  obtain ⟨j,b,rfl⟩ := R.full y
  obtain ⟨k,h⟩ := exists_gt (max i j)
  obtain ⟨u,e⟩ := R.move ((le_max_left i j).trans_lt h) a
  obtain ⟨v,l⟩ := R.move ((le_max_right i j).trans_lt h) b
  exact ⟨k,u,v,e.symm,l.symm⟩

end VerticalRow
end InfinitaryCombinatorics.MorassTwo.Stages
