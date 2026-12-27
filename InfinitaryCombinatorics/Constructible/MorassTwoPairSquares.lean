import InfinitaryCombinatorics.Constructible.MorassTwoPairRungs

/-! # Simultaneous native horizontal comparison along both cones

Retain the indices and embeddings from the two-cone construction.
The first point graph now acts as a horizontal map. On the same
tables each terminal horizontal map is visible from a least index.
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

def RealizesHorizontal (E : Ordinals.{u,v} M) (θ : Ordinal.{u}) (B C : M.Domain)
    (b c : OrdinalDiagram κ κ) (o : OrdinalCone b δ) (r : OrdinalCone c γ) : Prop :=
  ∃ a P D T F V g q R, ∃ ξ ν η : Ordinal.{u},
    ∃ u : δ.ToType ↪o ν.ToType, ∃ v : γ.ToType ↪o η.ToType,
      PairSequence_d (pairs E.zf) (E.val κ) B C a (E.val κ) P ∧
      PairTable_d (pairs E.zf) (E.val κ) (E.val κ) B C P D T ∧
      PairCap_d (pairs E.zf) (E.val κ) (E.val θ) B C P D T F V (E.val ξ) g q ∧
      E.CriticalPair κ θ ξ F V g q u v ∧
      FinalRungs_d (E.val κ) B C P F V (E.val ξ) g q R ∧
      E.HorizontalLimit κ F V P (E.val κ) (E.val κ) (E.val ξ) R ∧
      ∃ i x z : κ.ToType → κ.ToType, ∃ w y : κ.ToType → Ordinal.{u},
      ∃ p : ∀ l, (b.width l).ToType ↪o (w l).ToType,
      ∃ h : ∀ l, (c.width l).ToType ↪o (y l).ToType,
        StrictMono i ∧ (∀ l j, l < j → z l < x j) ∧
        (∀ l, E.PlacedPair P F b c l (i l) (x l) (z l) (w l) (y l) (p l) (h l)) ∧
        (∀ l j (lj : l < j), E.HorizontalSquare F V (E.point (i l)) (E.point (i j))
          (E.point (x l)) (E.point (x j)) (E.point (z l)) (E.point (z j))
          (p l) (p j) (h l) (h j) (b.leg l j lj) (c.leg l j lj)) ∧
        ∀ l, E.HorizontalSquare F V (E.point (i l)) (E.val κ)
          (E.point (x l)) (E.val κ) (E.point (z l)) (E.val ξ)
          (p l) u (h l) v (o.leg l) (r.leg l)

theorem ReadsCone.horizontal_limit (A : E.ReadsCone Γ B b o) (G : E.ReadsCone Λ C c r)
    (base : Base E.zf (E.val omega0) (E.val κ))
    (ht : M.IsHartogsNumber (pairs E.zf) (E.val θ) (E.val κ)) (dt : δ < θ) (gt : γ < θ) :
    E.RealizesHorizontal θ B C b c o r := by
  obtain ⟨a,P,D,T,F,V,g,q,ξ,ν,η,u,v,seq,tab,cap,pair,i,x,z,w,y,p,h,mi,inter,sites,_⟩ :=
    A.realize_pair G base ht dt gt
  have kt := E.lt.mp (base.next ht).1
  obtain ⟨R,book⟩ := cap.rungs ht.1 base.lim (A.plan kt dt) (G.plan kt gt) seq.run
  obtain ⟨⟨_,top,_,⟨_,ck⟩,uu⟩,_,_,_,⟨_,_,b₀,_⟩,⟨_,ce⟩,vv⟩ := id pair
  obtain ⟨_,_,tower,_⟩ := top.top b₀
  have up := tower.upper ht.1
  have kh := tower.2.2.2.2.2.1.predecessor_mem
  refine ⟨a,P,D,T,F,V,g,q,R,ξ,ν,η,u,v,seq,tab,cap,pair,book,
    reads_horizontal_limit up kh seq.1 book.2.1,i,x,z,w,y,p,h,mi,inter,sites,?_,?_⟩
  · intro l j lj
    obtain ⟨_,_,_,_,_,_,_,_,_,s,cx,cz,pp,hh⟩ := sites l
    obtain ⟨_,_,_,_,_,_,_,_,_,t,cy,cw,rr,ss⟩ := sites j
    obtain ⟨_,e,ee⟩ := A.chain.leg l j lj
    obtain ⟨_,m,mm⟩ := G.chain.leg l j lj
    exact horizontal_square up (up.ord.transitive _ kh _ (E.point_mem _))
      cx cy cz cw pp rr hh ss ee mm (book.1.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s t e m)
  intro l
  obtain ⟨_,_,_,_,_,_,_,_,_,s,cx,cz,pp,hh⟩ := sites l
  obtain ⟨_,e,ee⟩ := A.leg l
  obtain ⟨_,m,mm⟩ := G.leg l
  exact horizontal_square up kh cx ck cz ce pp uu hh vv ee mm
    (book.2.2 _ _ _ _ _ _ _ _ _ _ s e m)

end Ordinals
end InfinitaryCombinatorics.Constructible
