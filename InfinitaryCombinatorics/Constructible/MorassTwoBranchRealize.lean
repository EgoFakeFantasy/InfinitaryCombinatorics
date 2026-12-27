import InfinitaryCombinatorics.Constructible.MorassTwoBranchDecode

/-! # Realizing the comparisons of an ordinal forest

A single system of placements for every vertex and every prescribed edge.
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

variable {M : Structure.{v}} {E : Ordinals.{u,v} M} {Γ κ : Ordinal.{u}}
variable {B : M.Domain} {d : OrdinalForest κ Γ}

theorem ReadsForest.placed (a : E.ReadsForest B d) {P D U : M.Domain}
    (run : SiteRun E.zf (E.val κ) B P (E.val Γ))
    (v : ForestTable_d (pairs E.zf) (E.val κ) (E.val Γ) B P D U) (l : Γ.ToType) :
    ∃ i x : κ.ToType, ∃ w : Ordinal.{u}, ∃ p : (d.width l).ToType ↪o w.ToType,
      E.MarkedAt P D l i x w p := by
  obtain ⟨_,c⟩ := a.width l
  exact place_at run v.1 v.2.1 c

theorem ReadsForest.realize (a : E.ReadsForest B d) (base : Base E.zf (E.val omega0) (E.val κ)) :
    ∃ D₀ U₀ i₀ x₀ f₀ P D U,
      SiteSequence_d (pairs E.zf) (E.val κ) B D₀ U₀ i₀ x₀ f₀ (E.val Γ) P ∧
      ForestTable_d (pairs E.zf) (E.val κ) (E.val Γ) B P D U ∧
      ∃ i x : Γ.ToType → κ.ToType, ∃ w : Γ.ToType → Ordinal.{u},
      ∃ p : ∀ l, (d.width l).ToType ↪o (w l).ToType,
        StrictMono i ∧ StrictMono x ∧
        (∀ l, E.MarkedAt P D l (i l) (x l) (w l) (p l)) ∧
        ∀ l h (lh : d.edge l h), ∃ m, ∃ r : (w l).ToType ↪o (w h).ToType,
          ShiftAction_d D U (E.point (i l)) (E.point (x l)) (E.point (i h)) (E.point (x h)) m ∧
          RangeBound_d D (E.point (x h)) m ∧ E.Represents m r ∧
          ExactComparison (p l) (d.leg l h lh) r (p h) := by
  obtain ⟨D₀,U₀,i₀,x₀,f₀,P,D,U,seq,v⟩ := a.plan.build base
  choose i x w p sites using a.placed seq.run v
  have mono : StrictMono i := by
    intro l h lh
    obtain ⟨_,_,_,_,_,s,_⟩ := sites l
    obtain ⟨_,_,_,_,_,t,_⟩ := sites h
    exact E.point_lt.mp ((seq.run.strict s t).mp (E.point_lt.mpr lh))
  refine ⟨D₀,U₀,i₀,x₀,f₀,P,D,U,seq,v,i,x,w,p,mono,?_,sites,?_⟩
  · intro l h lh
    obtain ⟨_,_,_,_,_,s,_⟩ := sites l
    obtain ⟨_,_,_,_,_,t,_⟩ := sites h
    obtain ⟨_,_,ci,xa⟩ := (seq.run.state s).1.2.2.1
    have ay := (seq.run.link s t (E.point_lt.mpr lh)).2.2.1 _ _ ci
    exact E.point_lt.mp (((E.ordinal κ).mem (E.point_mem (x h))).transitive _ ay _ xa)
  intro l h lh
  obtain ⟨_,_,_,_,_,s,c,m⟩ := sites l
  obtain ⟨_,_,_,_,_,t,e,n⟩ := sites h
  obtain ⟨_,u,r⟩ := a.leg l h lh
  exact (change_iff ⟨base.ord,v.1.1⟩ (E.point_mem _) c e m r n).mp
    (v.2.1.2 _ _ _ _ _ _ _ _ _ _ _ _ _ s t u)

end Ordinals
end InfinitaryCombinatorics.Constructible
