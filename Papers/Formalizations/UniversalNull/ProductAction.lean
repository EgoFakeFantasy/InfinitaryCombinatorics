import Formalizations.UniversalNull.SplitExchange
import Formalizations.UniversalNull.ProductMap

/-! Equivariance and the exact fixed algebra of a carried pin. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

open Relative
open scoped InfinitaryCombinatorics.Forcing
variable {R W M N : Type u} [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra W]
    [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N]
    {f : CompleteLatticeHom R M} {k : CompleteLatticeHom R N} {g : CompleteLatticeHom R W}
    (c : Columns f g) (d : Columns k g)
    (i : CompleteLatticeHom M N) (hi : Function.Injective i) (e : ∀ t, i (f t) = k t)

structure ProductAction (c : Columns f g) (α : Dynamics M) where
  act : Dynamics (ProductBA f g)
  left : ∀ h x, act.map h (c.left x) = c.left (α.map h x)
  right : ∀ h w, act.map h (c.right w) = c.right w

def carriedAction (c : Columns f g) (α : Dynamics M) (fix : ∀ h t, α.map h (f t) = f t) :
    ProductAction c α :=
  let r := product_dynamics c α fix
  ⟨r.choose,r.choose_spec.1,r.choose_spec.2⟩

variable {α : Dynamics M} {β : Dynamics N}
    (L : ProductAction c α) (T : ProductAction d β)

theorem carry_action (eq : ∀ h x, β.map h (i x) = i (α.map h x))
    (h : Move) (x : ProductBA f g) :
    T.act.map h (carry c d i hi e x) = carry c d i hi e (L.act.map h x) := by
  have comm : (asComplete (T.act.map h)).comp (carry c d i hi e) =
      (carry c d i hi e).comp (asComplete (L.act.map h)) := by
    apply rectangle_ext c
    · intro z
      change T.act.map h (carry c d i hi e (c.left z)) =
        carry c d i hi e (L.act.map h (c.left z))
      rw [carry_left,T.left,L.left,carry_left,eq]
    intro w
    change T.act.map h (carry c d i hi e (c.right w)) =
      carry c d i hi e (L.act.map h (c.right w))
    rw [carry_right,T.right,L.right,carry_right]
  exact DFunLike.congr_fun comm x

theorem carry_fixed (fixed : ∀ z, z ∈ range i ↔ ∀ h, β.map h z = z) (v : ProductBA k g) :
    v ∈ range (carry c d i hi e) ↔ ∀ h, T.act.map h v = v := by
  let l := d.left.comp i
  have dense (x : ProductBA k g) (nx : x ≠ ⊥) (fix : ∀ h, T.act.map h x = x) :
      ∃ z w, l z ⊓ d.right w ≠ ⊥ ∧ l z ⊓ d.right w ≤ x := by
    obtain ⟨z,w,n,h⟩ := d.dense x nx
    refine ⟨project i z,w,fun eq => n (bot_unique ((inf_le_inf
      (OrderHomClass.mono d.left (le_map_project i z)) le_rfl).trans_eq eq)),?_⟩
    change d.left (i (project i z)) ⊓ d.right w ≤ x
    rw [← orbit_projection i β.map β.one β.mul fixed,_root_.map_iSup,iSup_inf_eq]
    apply iSup_le
    intro t
    have q := (T.act.map t).monotone h
    rwa [InfHomClass.map_inf,T.left,T.right,fix] at q
  have zero (z w) : l z ⊓ d.right w = ⊥ ↔ c.left z ⊓ c.right w = ⊥ := by
    change d.left (i z) ⊓ d.right w = ⊥ ↔ _
    rw [compatible_rectangle,compatible_rectangle,← e,← InfHomClass.map_inf]
    exact ⟨fun h => hi (h.trans (BotHomClass.map_bot i).symm),fun h => by
      rw [h,BotHomClass.map_bot]⟩
  obtain ⟨u,_,lu,ru,r⟩ := fixed_rectangle_column c l d.right T.act
    (fun t z => (T.left t (i z)).trans (congrArg d.left ((fixed _).mp ⟨z,rfl⟩ t)))
    T.right zero dense
  have e' : carry c d i hi e = u := rectangle_ext c _ _
    (fun z => (carry_left _ _ _ _ _ z).trans (lu z).symm)
    (fun w => (carry_right _ _ _ _ _ w).trans (ru w).symm)
  rw [e']
  exact r _

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
