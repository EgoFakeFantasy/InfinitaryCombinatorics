import InfinitaryCombinatorics.Constructible.MorassTwoNativeClosedMarks
import InfinitaryCombinatorics.Constructible.MorassTwoNativeSites
import InfinitaryCombinatorics.Constructible.MorassTwoPairRun

/-! # Reading the simultaneous placement on native ordinals

All comparisons of the two diagrams use a common upper leg at
each pair of times. The two increasing marks and the two native
pullback identities live over the same final tables.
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

variable {Γ : Ordinal.{u}} {P B C : M.Domain} {b c : OrdinalDiagram κ Γ}

def PlacedPair (E : Ordinals.{u,v} M) (P D : M.Domain) (b c : OrdinalDiagram κ Γ)
    (l : Γ.ToType) (i x z : κ.ToType) (δ ξ : Ordinal.{u})
    (p : (b.width l).ToType ↪o δ.ToType) (q : (c.width l).ToType ↪o ξ.ToType) : Prop :=
  x < z ∧ δ < κ ∧ ξ < κ ∧ ∃ F V f g A W,
    PairAt_d P (E.point l) F V (E.point i) (E.point x) f (E.point z) g ∧
    Cell_d D (E.point x) (E.val δ) A ∧ Cell_d D (E.point z) (E.val ξ) W ∧
    E.Represents f p ∧ E.Represents g q

def TwinComparison (E : Ordinals.{u,v} M) (D U i j x y z w : M.Domain)
    (f₀ : σ.ToType ↪o δ.ToType) (g₀ : β.ToType ↪o ν.ToType)
    (p₀ : τ.ToType ↪o ξ.ToType) (q₀ : γ.ToType ↪o η.ToType)
    (s₀ : σ.ToType ↪o β.ToType) (t₀ : τ.ToType ↪o γ.ToType) : Prop :=
  ∃ a A c C m h, Cell_d U i a A ∧ Cell_d U j c C ∧ Leg_d U i j m ∧
    LevelMap_d a c m h ∧ TwinGap_d h x y z w ∧
    (∃ d, ∃ d₀ : δ.ToType ↪o ν.ToType, PointGraph_d D x y m d ∧ E.Represents d d₀ ∧
      ∀ u v, d₀ u = g₀ v ↔ ∃ r, f₀ r = u ∧ s₀ r = v) ∧
    (∃ e, ∃ e₀ : ξ.ToType ↪o η.ToType, PointGraph_d D z w m e ∧ E.Represents e e₀ ∧
      ∀ u v, e₀ u = q₀ v ↔ ∃ r, p₀ r = u ∧ t₀ r = v)

theorem ReadsPlan.place_pair (a : E.ReadsPlan B b) (d : E.ReadsPlan C c)
    (run : PairRun E.zf (E.val κ) B C P (E.val Γ))
    (v : PairTable_d (pairs E.zf) (E.val κ) (E.val Γ) B C P D U) (l : Γ.ToType) :
    ∃ i x z : κ.ToType, ∃ δ ξ : Ordinal.{u}, ∃ p q, E.PlacedPair P D b c l i x z δ ξ p q := by
  obtain ⟨_,_,_,_,_,_,_,s,old,_⟩ := run.atPair _ (E.point_mem l)
  obtain ⟨i,rfl⟩ := E.points (old.1.1.small (E.ordinal κ))
  obtain ⟨x,rfl⟩ := E.points (old.1.label (E.ordinal κ))
  obtain ⟨z,rfl⟩ := E.points (old.second.label (E.ordinal κ))
  obtain ⟨_,u⟩ := a.width l
  obtain ⟨_,t⟩ := d.width l
  obtain ⟨_,_,_,low,high⟩ := v.2.1.1 _ _ _ _ _ _ _ _ s
  obtain ⟨_,_,cx,r⟩ := low _ _ u
  obtain ⟨_,_,cz,e⟩ := high _ _ t
  obtain ⟨δ,dk,rfl⟩ := (E.members κ _).mp (v.1.2.1 _ (E.point_mem x) _ _ cx)
  obtain ⟨ξ,xk,rfl⟩ := (E.members κ _).mp (v.1.2.1 _ (E.point_mem z) _ _ cz)
  obtain ⟨p,pp⟩ := represents_iff.mpr r
  obtain ⟨q,qq⟩ := represents_iff.mpr e
  exact ⟨i,x,z,δ,ξ,p,q,E.point_lt.mp old.2.1,dk,xk,_,_,_,_,_,_,s,cx,cz,pp,qq⟩

theorem ReadsPlan.realize_pair (a : E.ReadsPlan B b) (d : E.ReadsPlan C c)
    (base : Base E.zf (E.val omega0) (E.val κ)) :
    ∃ r P D U, PairSequence_d (pairs E.zf) (E.val κ) B C r (E.val Γ) P ∧
      PairTable_d (pairs E.zf) (E.val κ) (E.val Γ) B C P D U ∧
      ∃ i x z : Γ.ToType → κ.ToType, ∃ w v : Γ.ToType → Ordinal.{u},
      ∃ p : ∀ l, (b.width l).ToType ↪o (w l).ToType,
      ∃ q : ∀ l, (c.width l).ToType ↪o (v l).ToType,
        StrictMono i ∧ (∀ l h, l < h → z l < x h) ∧
        (∀ l, E.PlacedPair P D b c l (i l) (x l) (z l) (w l) (v l) (p l) (q l)) ∧
        ∀ l h (lh : l < h), E.TwinComparison D U (E.point (i l)) (E.point (i h))
          (E.point (x l)) (E.point (x h)) (E.point (z l)) (E.point (z h))
          (p l) (p h) (q l) (q h) (b.leg l h lh) (c.leg l h lh) := by
  obtain ⟨r,P,D,U,seq,out⟩ := a.plan.build_pair d.plan base
  choose i x z w v p q sites using a.place_pair d seq.run out
  refine ⟨r,P,D,U,seq,out,i,x,z,w,v,p,q,?_,?_,sites,?_⟩
  · intro l h lh
    obtain ⟨_,_,_,_,_,_,_,_,_,s,_⟩ := sites l
    obtain ⟨_,_,_,_,_,_,_,_,_,t,_⟩ := sites h
    exact E.point_lt.mp (seq.run.link s t (E.point_lt.mpr lh)).1
  · intro l h lh
    obtain ⟨_,_,_,_,_,_,_,_,_,s,_⟩ := sites l
    obtain ⟨_,_,_,_,_,_,_,_,_,t,_⟩ := sites h
    obtain ⟨_,_,k,l'⟩ := (seq.run.state s).1.2.2.1
    have le := (seq.run.link s t (E.point_lt.mpr lh)).2.2.1 _ _ k
    exact E.point_lt.mp (((E.ordinal κ).mem (E.point_mem (x h))).transitive _ le _ l')
  intro l h lh
  obtain ⟨_,_,_,_,_,_,_,_,_,s,cx,cz,ff,pp⟩ := sites l
  obtain ⟨_,_,_,_,_,_,_,_,_,t,cy,cw,gg,qq⟩ := sites h
  obtain ⟨_,u,ss⟩ := a.leg l h lh
  obtain ⟨_,e,tt⟩ := d.leg l h lh
  have arc := (out.2.1.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s t).2 _ _ u e
  exact (twin_arc_iff ⟨base.ord,out.1.1⟩ (E.point_mem _) (E.point_mem _) (E.point_mem _)
    (E.point_mem _) cx cy cz cw ff gg pp qq ss tt).mp arc

end Ordinals
end InfinitaryCombinatorics.Constructible
