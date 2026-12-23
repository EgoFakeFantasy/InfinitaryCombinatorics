import Formalizations.UniversalNull.TileProjection

/-! The same completed relative product preserves strict state names
in both directions. Its right map is the map used for the fixed algebra. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set InfinitaryCombinatorics.Forcing SamplerState
open scoped InfinitaryCombinatorics.Forcing ENNReal

namespace Relative
universe u

open Filter
variable {M A W : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra A]
    [CompleteBooleanAlgebra W] (f : CompleteLatticeHom M A) (g : CompleteLatticeHom M W)

structure Columns (f : CompleteLatticeHom M A) (g : CompleteLatticeHom M W) where
  left : CompleteLatticeHom A (ProductBA f g)
  right : CompleteLatticeHom W (ProductBA f g)
  injL : Function.Injective left
  injR : Function.Injective right
  projL : ∀ p : ProductOrder f g, project left (cone p) = (leftCoord f g p).val
  projR : ∀ p : ProductOrder f g, project right (cone p) = p.val.2

theorem columns (fi : Function.Injective f) (gi : Function.Injective g) :
    Nonempty (Columns f g) := by
  obtain ⟨i,ii,hi⟩ := embed_positive _ (left_projection f g gi)
  obtain ⟨k,ki,hk⟩ := embed_positive _ (right_projection f g fi)
  exact ⟨⟨i,k,ii,ki,hi,hk⟩⟩

variable {f g} (c : Columns f g)

theorem Columns.right_eq (t : W) : c.right t = Relative.right (foot f g) t :=
  realizes_right f g c.right c.projR t

theorem Columns.comm (fi : Function.Injective f) (t : M) :
    c.left (f t) = c.right (g t) :=
  commutes f g fi c.left c.right c.projL c.projR t

include c in
theorem Columns.dense (b : ProductBA f g) (h : b ≠ ⊥) :
    ∃ a t, c.left a ⊓ c.right t ≠ ⊥ ∧ c.left a ⊓ c.right t ≤ b :=
  dense_tiles f g c.left c.right c.projL c.projR b h

open Classical in
theorem Columns.toRight {p : Point M → A → ℝ≥0∞} (hp : StrictName (project f) p) :
    ∃ q : Point W → ProductBA f g → ℝ≥0∞, StrictName (project c.right) q ∧
      (∀ a, ∀ᶠ x in residual (Point W),
        q x (c.left a) = p (stonePull g.toBoundedLatticeHom x) a) ∧
      ∀ a t, ∀ᶠ x in residual (Point W), q x (c.left a ⊓ c.right t) =
        if x t then p (stonePull g.toBoundedLatticeHom x) a else 0 :=
  strict_square f.toBoundedLatticeHom g.toBoundedLatticeHom c.left.toBoundedLatticeHom
    c.right.toBoundedLatticeHom _ _ _ (proj_gc f) (proj_gc g) (proj_gc c.right)
    (left_correct f g c.left c.right c.projL c.projR) c.dense p hp

open Classical in
theorem Columns.toLeft (fi : Function.Injective f) {p : Point M → W → ℝ≥0∞}
    (hp : StrictName (project g) p) :
    ∃ q : Point A → ProductBA f g → ℝ≥0∞, StrictName (project c.left) q ∧
      (∀ t, ∀ᶠ x in residual (Point A),
        q x (c.right t) = p (stonePull f.toBoundedLatticeHom x) t) ∧
      ∀ t a, ∀ᶠ x in residual (Point A), q x (c.right t ⊓ c.left a) =
        if x a then p (stonePull f.toBoundedLatticeHom x) t else 0 := by
  refine strict_square g.toBoundedLatticeHom f.toBoundedLatticeHom c.right.toBoundedLatticeHom
    c.left.toBoundedLatticeHom _ _ _ (proj_gc g) (proj_gc f) (proj_gc c.left)
    (right_correct f g fi c.left c.right c.projL c.projR) ?_ p hp
  intro b h
  obtain ⟨a,t,ne,le⟩ := c.dense b h
  exact ⟨t,a,by rw [inf_comm]; exact ne,by rw [inf_comm]; exact le⟩


open Classical in
theorem Columns.pushRight {p : Point W → A → ℝ≥0∞} (hp : StrictName (foot f g) p) :
    ∃ q : Point W → ProductBA f g → ℝ≥0∞, StrictName (project c.right) q ∧
      (∀ a, ∀ᶠ x in residual (Point W),
        q x (c.left a) = p x a) ∧
      ∀ a t, ∀ᶠ x in residual (Point W), q x (c.left a ⊓ c.right t) =
        if x t then p x a else 0 :=
  strict_push f.toBoundedLatticeHom g.toBoundedLatticeHom c.left.toBoundedLatticeHom
    c.right.toBoundedLatticeHom _ _ _ (proj_gc f) (proj_gc g) (proj_gc c.right)
    (left_correct f g c.left c.right c.projL c.projR) c.dense p hp

open Classical in
theorem Columns.pushLeft (fi : Function.Injective f) {p : Point A → W → ℝ≥0∞}
    (hp : StrictName (foot g f) p) :
    ∃ q : Point A → ProductBA f g → ℝ≥0∞, StrictName (project c.left) q ∧
      (∀ t, ∀ᶠ x in residual (Point A),
        q x (c.right t) = p x t) ∧
      ∀ t a, ∀ᶠ x in residual (Point A), q x (c.right t ⊓ c.left a) =
        if x a then p x t else 0 := by
  refine strict_push g.toBoundedLatticeHom f.toBoundedLatticeHom c.right.toBoundedLatticeHom
    c.left.toBoundedLatticeHom _ _ _ (proj_gc g) (proj_gc f) (proj_gc c.left)
    (right_correct f g fi c.left c.right c.projL c.projR) ?_ p hp
  intro b h
  obtain ⟨a,t,ne,le⟩ := c.dense b h
  exact ⟨t,a,by rw [inf_comm]; exact ne,by rw [inf_comm]; exact le⟩

end Relative

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
