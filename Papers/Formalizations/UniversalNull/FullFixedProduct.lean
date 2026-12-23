import Formalizations.UniversalNull.ProductSamplerData

/-! When the common algebra is precisely the old fixed algebra, the new
fixed algebra is precisely the right factor. Strict probabilities can
also be transferred to the opposite presentation of this product. -/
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

variable {α : Dynamics M} (L : ProductAction c α)

theorem ProductAction.full_fixed (fi : Function.Injective f)
    (fixed : ∀ x, x ∈ range f ↔ ∀ h, α.map h x = x) (v : ProductBA f g) :
    v ∈ range c.right ↔ ∀ h, L.act.map h v = v := by
  constructor
  · rintro ⟨w,rfl⟩ h
    exact L.right h w
  intro invariant
  have dense (x : ProductBA f g) (nx : x ≠ ⊥) (fix : ∀ h, L.act.map h x = x) :
      ∃ w, c.right w ≠ ⊥ ∧ c.right w ≤ x := by
    obtain ⟨z,w,n,h⟩ := c.dense x nx
    refine ⟨g (project f z) ⊓ w,?_⟩
    rw [InfHomClass.map_inf,← c.comm fi]
    refine ⟨fun eq => n (bot_unique ((inf_le_inf
      (OrderHomClass.mono c.left (le_map_project f z)) le_rfl).trans_eq eq)),?_⟩
    rw [← orbit_projection f α.map α.one α.mul fixed,_root_.map_iSup,iSup_inf_eq]
    apply iSup_le
    intro t
    have q := (L.act.map t).monotone h
    rwa [InfHomClass.map_inf,L.left,L.right,fix] at q
  have sp := invariant_span c.right L.act (fun w h => L.right h w) dense v invariant
  refine ⟨⨆ w, ⨆ _ : c.right w ≤ v, w,?_⟩
  simp only [_root_.map_iSup]
  refine le_antisymm (iSup₂_le fun _ l => l) (sp.2 ?_)
  rintro _ ⟨l,w,rfl⟩
  exact le_iSup₂_of_le w l le_rfl

theorem opposite_quotients (z : Columns g f) (fi : Function.Injective f) (gi : Function.Injective g)
    (p : Over c.left) (q : Over c.right) :
    Nonempty (Over z.left) ∧ Nonempty (Over z.right) := by
  have pl : StrictName (foot g f) (fun x w => p.val x (c.right w)) := by
    refine ⟨fun x => (p.property.charge x).pull c.right.toBoundedLatticeHom,
      fun w => p.property.read _,fun w => ?_⟩
    rw [show foot g f w = project c.left (c.right w) from
      (right_correct f g fi c.left c.right c.projL c.projR w).symm]
    exact p.property.support _
  have qr : StrictName (foot f g) (fun x t => q.val x (c.left t)) := by
    refine ⟨fun x => (q.property.charge x).pull c.left.toBoundedLatticeHom,
      fun t => q.property.read _,fun t => ?_⟩
    rw [← left_correct f g c.left c.right c.projL c.projR]
    exact q.property.support _
  obtain ⟨p',hp,_,_⟩ := z.pushLeft gi qr
  obtain ⟨q',hq,_,_⟩ := z.pushRight pl
  exact ⟨⟨⟨p',hp⟩⟩,⟨⟨q',hq⟩⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
