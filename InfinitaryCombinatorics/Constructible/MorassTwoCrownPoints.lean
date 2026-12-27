import InfinitaryCombinatorics.Constructible.MorassTwoCrownEncode

/-! # All comparisons terminate at one actual marking

Read the terminal action in the enlarged diagrams. The old point action is
kept in its original coordinates by the copying equality.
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

variable {q : OrdinalCone d δ} {h : δ.ToType ↪o ν.ToType}

theorem ReadsCone.compare (a : E.ReadsCone Γ B d q)
    (v : Crown_d (pairs E.zf) (E.val κ) (E.val θ) (E.val δ) B P D T J Y L F W g)
    (mark : E.CriticalMark κ θ F W g h)
    {l i x : κ.ToType} {w : Ordinal.{u}} {p : (d.width l).ToType ↪o w.ToType}
    (site : E.PlacedMark P D d l i x w p) :
    ∃ m, ∃ r : w.ToType ↪o ν.ToType,
      ShiftAction_d F W (E.point i) (E.point x) (E.val κ) (E.val κ) m ∧
      RangeBound_d F (E.val κ) m ∧ E.Represents m r ∧
      ExactComparison p (q.leg l) r h := by
  obtain ⟨_,_,_,_,_,s,c,u⟩ := site
  obtain ⟨_,top,⟨_,_,e,ka⟩,⟨_,b⟩,r⟩ := mark
  obtain ⟨_,_,t,_⟩ := top.top e
  have st := (t.upper (E.ordinal θ)).low
  have kn := st.down t.2.1.predecessor_mem ka
  have cx := (v.2.2.2.2.2.1 _ (E.point_mem x) _ _).mpr c
  obtain ⟨_,cl⟩ := a.chain.width l
  obtain ⟨_,m,n⟩ := a.leg l
  exact (change_iff st kn cx b u n r).mp (v.change s cl m).2

end Ordinals
end InfinitaryCombinatorics.Constructible
