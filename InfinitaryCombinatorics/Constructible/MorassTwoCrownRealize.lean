import InfinitaryCombinatorics.Constructible.MorassTwoCrownPoints

/-! # Simultaneous comparisons up to and including κ

All exact intersections and gap equations refer to maps in the final tower.
The same marking at each early site works for the entire system.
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
namespace Ordinals

variable {M : Structure.{v}} {E : Ordinals.{u,v} M} {κ θ δ ν : Ordinal.{u}}
variable {Γ B P D T J Y L F W g : M.Domain} {d : OrdinalDiagram κ κ}

def RealizesCone (E : Ordinals.{u,v} M) (θ : Ordinal.{u}) (B : M.Domain)
    (d : OrdinalDiagram κ κ) (q : OrdinalCone d δ) : Prop :=
  ∃ P D T J Y L F W g, Crown_d (pairs E.zf) (E.val κ) (E.val θ) (E.val δ) B P D T J Y L F W g ∧
    ∃ ν : Ordinal.{u}, ∃ u : δ.ToType ↪o ν.ToType, E.CriticalMark κ θ F W g u ∧
      ∃ i x : κ.ToType → κ.ToType, ∃ w : κ.ToType → Ordinal.{u},
      ∃ p : ∀ l, (d.width l).ToType ↪o (w l).ToType,
        StrictMono i ∧ StrictMono x ∧
        (∀ l, E.PlacedMark P F d l (i l) (x l) (w l) (p l)) ∧
        (∀ l h (lh : l < h), ∃ m, ∃ r : (w l).ToType ↪o (w h).ToType,
          ShiftAction_d F W (E.point (i l)) (E.point (x l)) (E.point (i h)) (E.point (x h)) m ∧
          RangeBound_d F (E.point (x h)) m ∧ E.Represents m r ∧
          ExactComparison (p l) (d.leg l h lh) r (p h)) ∧
        ∀ l, ∃ m, ∃ r : (w l).ToType ↪o ν.ToType,
          ShiftAction_d F W (E.point (i l)) (E.point (x l)) (E.val κ) (E.val κ) m ∧
          RangeBound_d F (E.val κ) m ∧ E.Represents m r ∧
          ExactComparison (p l) (q.leg l) r u

theorem ReadsCone.realize {q : OrdinalCone d δ} (a : E.ReadsCone Γ B d q)
    (base : Base E.zf (E.val omega0) (E.val κ))
    (ht : M.IsHartogsNumber (pairs E.zf) (E.val θ) (E.val κ)) (dt : δ < θ) :
    E.RealizesCone θ B d q := by
  have plan := a.plan (E.lt.mp (base.next ht).1) dt
  obtain ⟨_,_,_,_,_,start⟩ := (plan.2.1.forest E.zf).initial base
  obtain ⟨P,D,T,J,Y,tab,seq,i,x,w,p,mi,mx,sites,_⟩ := a.chain.realize base start
  obtain ⟨L,F,W,g,v⟩ := plan.finish base ht seq tab
  obtain ⟨ν,u,mark⟩ := criticalMark_iff.mp v.mark
  have newSite (l) : E.PlacedMark P F d l (i l) (x l) (w l) (p l) := by
    obtain ⟨wk,_,_,_,_,s,c,e⟩ := sites l
    exact ⟨wk,_,_,_,_,s,(v.2.2.2.2.2.1 _ (E.point_mem _) _ _).mpr c,e⟩
  refine ⟨P,D,T,J,Y,L,F,W,g,v,ν,u,mark,i,x,w,p,mi,mx,newSite,?_,
    fun l => a.compare v mark (sites l)⟩
  intro l h lh
  obtain ⟨_,_,_,_,_,s,c,b⟩ := newSite l
  obtain ⟨_,_,_,_,_,t,e,n⟩ := newSite h
  obtain ⟨_,m,r⟩ := a.chain.leg l h lh
  obtain ⟨top,⟨_,_,cell,ka⟩,_⟩ := v.mark
  obtain ⟨_,_,tw,_⟩ := top.top cell
  have st := (tw.upper ht.1).low
  have kn := st.down tw.2.1.predecessor_mem ka
  exact (change_iff st (st.down kn (E.point_mem _)) c e b r n).mp
    ((v.record base).2 _ _ _ _ _ _ _ _ _ _ _ _ _ s t m)

end Ordinals
end InfinitaryCombinatorics.Constructible
