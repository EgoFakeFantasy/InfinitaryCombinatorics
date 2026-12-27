import InfinitaryCombinatorics.Constructible.MorassTwoNativePairTop

/-! # Two cones on a single tower

The same sites, marks and final tables realize every old comparison
and every pair of arrows to the endpoints. The native order embeddings
are readings of the original model codes.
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

variable {Γ Λ B C : M.Domain} {b c : OrdinalDiagram κ κ}
variable {o : OrdinalCone b δ} {r : OrdinalCone c γ}

def RealizesPair (E : Ordinals.{u,v} M) (θ : Ordinal.{u}) (B C : M.Domain)
    (b c : OrdinalDiagram κ κ) (o : OrdinalCone b δ) (r : OrdinalCone c γ) : Prop :=
  ∃ a P D T F V g q, ∃ ξ ν η : Ordinal.{u},
    ∃ u : δ.ToType ↪o ν.ToType, ∃ v : γ.ToType ↪o η.ToType,
      PairSequence_d (pairs E.zf) (E.val κ) B C a (E.val κ) P ∧
      PairTable_d (pairs E.zf) (E.val κ) (E.val κ) B C P D T ∧
      PairCap_d (pairs E.zf) (E.val κ) (E.val θ) B C P D T F V (E.val ξ) g q ∧
      E.CriticalPair κ θ ξ F V g q u v ∧
      ∃ i x z : κ.ToType → κ.ToType, ∃ w y : κ.ToType → Ordinal.{u},
      ∃ p : ∀ l, (b.width l).ToType ↪o (w l).ToType,
      ∃ h : ∀ l, (c.width l).ToType ↪o (y l).ToType,
        StrictMono i ∧ (∀ l j, l < j → z l < x j) ∧
        (∀ l, E.PlacedPair P F b c l (i l) (x l) (z l) (w l) (y l) (p l) (h l)) ∧
        (∀ l j (lj : l < j), E.TwinComparison F V (E.point (i l)) (E.point (i j))
          (E.point (x l)) (E.point (x j)) (E.point (z l)) (E.point (z j))
          (p l) (p j) (h l) (h j) (b.leg l j lj) (c.leg l j lj)) ∧
        ∀ l, E.TwinComparison F V (E.point (i l)) (E.val κ)
          (E.point (x l)) (E.val κ) (E.point (z l)) (E.val ξ)
          (p l) u (h l) v (o.leg l) (r.leg l)

theorem ReadsCone.realize_pair (A : E.ReadsCone Γ B b o) (G : E.ReadsCone Λ C c r)
    (base : Base E.zf (E.val omega0) (E.val κ))
    (ht : M.IsHartogsNumber (pairs E.zf) (E.val θ) (E.val κ)) (dt : δ < θ) (gt : γ < θ) :
    E.RealizesPair θ B C b c o r := by
  have kt := E.lt.mp (base.next ht).1
  have one := A.plan kt dt
  have two := G.plan kt gt
  obtain ⟨a,P,D,T,seq,tab,i,x,z,w,y,p,h,mi,inter,sites,_⟩ := A.chain.realize_pair G.chain base
  obtain ⟨F,V,_,g,q,cap⟩ := one.finish_pair two base ht seq tab
  obtain ⟨ξ,ν,η,u,v,rfl,pair⟩ := criticalPair_iff.mp (cap.top one two)
  have here (l) : E.PlacedPair P F b c l (i l) (x l) (z l) (w l) (y l) (p l) (h l) := by
    obtain ⟨xz,wk,yk,_,_,_,_,_,_,s,cx,cz,pp,hh⟩ := sites l
    exact ⟨xz,wk,yk,_,_,_,_,_,_,s,(cap.1 _ (E.point_mem _) _ _).mpr cx,
      (cap.1 _ (E.point_mem _) _ _).mpr cz,pp,hh⟩
  obtain ⟨⟨_,top,_,⟨_,ck⟩,uu⟩,kx,_,_,⟨_,_,b₀,xa⟩,⟨_,ce⟩,vv⟩ := id pair
  obtain ⟨_,_,tower,_⟩ := top.top b₀
  have st := (tower.upper ht.1).low
  have xn := st.down tower.2.1.predecessor_mem xa
  have kn := st.down xn (E.into kx)
  refine ⟨a,P,D,T,F,V,g,q,ξ,ν,η,u,v,seq,tab,cap,pair,i,x,z,w,y,p,h,mi,inter,here,?_,?_⟩
  · intro l j lj
    obtain ⟨_,_,_,_,_,_,_,_,_,s,cx,cz,pp,hh⟩ := here l
    obtain ⟨_,_,_,_,_,_,_,_,_,t,cy,cw,rr,ss⟩ := here j
    obtain ⟨_,e,ee⟩ := A.chain.leg l j lj
    obtain ⟨_,m,mm⟩ := G.chain.leg l j lj
    have arc := (cap.2.2.1.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s t).2 _ _ e m
    exact (twin_arc_iff st (st.down kn (E.point_mem _)) (st.down kn (E.point_mem _))
      (st.down kn (E.point_mem _)) (st.down kn (E.point_mem _)) cx cy cz cw pp rr hh ss ee mm).mp arc
  intro l
  obtain ⟨_,_,_,_,_,_,_,_,_,s,cx,cz,pp,hh⟩ := here l
  obtain ⟨_,e,ee⟩ := A.leg l
  obtain ⟨_,m,mm⟩ := G.leg l
  exact (twin_arc_iff st (st.down kn (E.point_mem _)) kn (st.down kn (E.point_mem _)) xn
    cx ck cz ce pp uu hh vv ee mm).mp (cap.arc s e m)

end Ordinals
end InfinitaryCombinatorics.Constructible
