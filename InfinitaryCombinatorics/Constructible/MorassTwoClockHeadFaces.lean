import InfinitaryCombinatorics.Constructible.MorassTwoClockHeadRead

/-! # Commuting endpoint squares and recovery of the internal table

The terminal equations recover every row through an actual
horizontal map. Uniqueness of endpoint ancestors then identifies
the whole coded table, including its marks at the limit levels.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Morass
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.MorassTwo
open InfinitaryCombinatorics.MorassTwo

universe u v
open InfinitaryCombinatorics.Jensen.Thinning

namespace Ordinals

variable {M : Structure.{v}} {E : Ordinals.{u,v} M} {σ τ δ β ν α κ θ γ ξ η μ : Ordinal.{u}}
variable {D U i j k x y z w f g p q t s m n e d a b r u' v' l : M.Domain}

variable {Γ C F V N R : M.Domain} {B : OrdinalDiagram κ κ} {Q : OrdinalCone B γ}
  {P : κ.ToType ↪o ξ.ToType} {T : γ.ToType ↪o η.ToType}
  {W : κ.ToType → Ordinal.{u}} {U₀ : ∀ i, (B.width i).ToType ↪o (W i).ToType}
variable {S A : M.Domain} {H₀ : ∀ i, (B.width i).ToType ↪o (W i).ToType}
  {p₀ : γ.ToType ↪o ν.ToType} {s₀ : γ.ToType ↪o η.ToType} {d₀ : ν.ToType ↪o η.ToType}

theorem ReadsClock.endpoint_faces (read : E.ReadsClock F p q S B P s₀ W H₀)
    (cone : E.ReadsCone Γ C B Q)
    (w₀ : ClockEndpoints E.zf (E.val κ) (E.val θ) (E.val γ) Γ C F N (E.val ξ) d g q p)
    (hits : HitsMarks_d q d)
    (h : EndpointProfiles_d (pairs E.zf) C (E.val κ) F (E.val ξ) d q p S) :
    E.EndpointFaces F d Q P s₀ W H₀ := by
  have st := w₀.ctx.st
  have xn := w₀.ctx.ξn
  constructor
  · intro i n v
    obtain ⟨_,_,is',cb,ss⟩ := read.rows i
    obtain ⟨_,cx⟩ := read.target
    obtain ⟨_,cj⟩ := cone.chain.width i
    obtain ⟨_,u,mm⟩ := cone.leg i
    have row := w₀.read ((h.1.2 _ _).mp is') (read.levels.2 i) cj u
    obtain ⟨_,nn⟩ := represents_iff.mpr (st.arrow xn cb cx v.1)
    refine ⟨_,nn,fun x => E.point_inj ?_⟩
    exact Transitions.value_unique nn.1 (nn.2 _) (row.read w₀.ctx mm.arrow v.1
      (v.hits st xn w₀.leg hits) (ss.2 x) (mm.2 x) (read.last.2 _))
  intro i j ij n v
  obtain ⟨_,_,ir,ca,rr⟩ := read.rows i
  obtain ⟨_,_,js,cb,ss⟩ := read.rows j
  obtain ⟨_,u,mm⟩ := cone.chain.leg i j ij
  obtain ⟨_,nn⟩ := represents_iff.mpr (st.arrow (st.down xn (E.point_mem (P j))) ca cb v.1)
  exact ⟨_,nn,(rr.endpoint_square mm nn ss).mp
    (h.2.2.1 _ _ _ _ _ _ _ _ (read.levels.2 i) (read.levels.2 j) ir js u v)⟩

theorem ReadsClock.endpoint_table (read : E.ReadsClock F p q S B P s₀ W H₀)
    (cone : E.ReadsCone Γ C B Q)
    (w₀ : ClockEndpoints E.zf (E.val κ) (E.val θ) (E.val γ) Γ C F N (E.val ξ) d g q p)
    (faces : E.EndpointFaces F d Q P s₀ W H₀) :
    EndpointTable_d C (E.val κ) F (E.val ξ) q p S := by
  obtain ⟨X,fn⟩ := read.table
  have row j s (e : Rd_entry_d j s S) :
      EndpointRow_d C (E.val κ) F (E.val ξ) q p j s := by
    obtain ⟨i,rfl⟩ := E.points (fn.bound_l e).1
    obtain ⟨_,ci⟩ := cone.chain.width i
    obtain ⟨_,u,mm⟩ := cone.leg i
    obtain ⟨_,_,_,ca,_⟩ := read.rows i
    have v := read.levels.2 i
    obtain ⟨_,_,_,n,_⟩ := (Stem_d.last w₀.leg).factor w₀.ctx.st w₀.ctx.ξn
      (w₀.clock.2.1 _ _ v) (E.point_mem (P i))
    obtain ⟨_,nn,h⟩ := faces.1 i _ n
    have ss := read.row e
    refine ⟨_,_,_,_,v,ci,u,⟨_,_,ca,ss.arrow⟩,?_⟩
    intro k x kx
    obtain ⟨a,rfl,rfl⟩ := ss.pair kx
    refine ⟨_,_,mm.2 a,read.last.2 _,_,n.1,?_⟩
    rw [← h a]
    exact nn.2 _
  refine ⟨⟨X,fn⟩,fun j s => ⟨row j s,?_⟩⟩
  intro h
  obtain ⟨_,_,_,_,_,_,m,_⟩ := id h
  obtain ⟨_,_,e⟩ := fn.2.1 j m.1
  exact w₀.unique (row _ _ e) h ▸ e

end Ordinals
end InfinitaryCombinatorics.Constructible
