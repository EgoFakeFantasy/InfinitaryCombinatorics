import InfinitaryCombinatorics.Constructible.MorassTwoNativePlan

/-! # Simultaneous native comparison squares for a full run

One choice of the markings works for every pair of indices. The
horizontal arrows are carried by actual embeddings in the same upper
diagram. No external graph is assumed to be an element of the model.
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
variable {B : M.Domain} {d : OrdinalDiagram κ Γ}

variable {b : OrdinalDiagram κ κ} {D₀ U₀ i₀ x₀ f₀ : M.Domain}

theorem ReadsPlan.realize (a : E.ReadsPlan B b) (base : Base E.zf (E.val omega0) (E.val κ))
    (init : InitialSite_d (pairs E.zf) (E.val κ) B (E.val κ) D₀ U₀ i₀ x₀ f₀) :
    ∃ P D U J Y, SiteTable_d (pairs E.zf) (E.val κ) B P D U J Y ∧
      SiteSequence_d (pairs E.zf) (E.val κ) B D₀ U₀ i₀ x₀ f₀ (E.val κ) P ∧
      ∃ i x : κ.ToType → κ.ToType, ∃ w : κ.ToType → Ordinal.{u},
      ∃ p : ∀ l, (b.width l).ToType ↪o (w l).ToType,
        StrictMono i ∧ StrictMono x ∧
        (∀ l, E.PlacedMark P D b l (i l) (x l) (w l) (p l)) ∧
        ∀ l h (lh : l < h), ∃ m, ∃ r : (w l).ToType ↪o (w h).ToType,
          ShiftAction_d D U (E.point (i l)) (E.point (x l)) (E.point (i h)) (E.point (x h)) m ∧
          RangeBound_d D (E.point (x h)) m ∧ E.Represents m r ∧
          ExactComparison (p l) (b.leg l h lh) r (p h) := by
  obtain ⟨P,seq⟩ := a.plan.realize base init
  obtain ⟨D,U,J,Y,v⟩ := seq.run.complete base a.plan
  choose i x w p sites using a.placed seq.run v
  have mono : StrictMono i := by
    intro l h lh
    obtain ⟨_,_,_,_,_,s,_⟩ := sites l
    obtain ⟨_,_,_,_,_,t,_⟩ := sites h
    exact E.point_lt.mp ((seq.run.strict s t).mp (E.point_lt.mpr lh))
  obtain ⟨proper,_,_,shift,hit,_,act⟩ := id v
  refine ⟨P,D,U,J,Y,v,seq,i,x,w,p,mono,?_,sites,?_⟩
  · intro l h lh
    have see k : Rd_entry_d (E.point (i k)) (E.point (x k)) Y := by
      obtain ⟨_,_,_,_,_,s,_⟩ := sites k
      exact (hit _ _).mpr ⟨_,_,_,_,s⟩
    exact E.point_lt.mp ((shift.1.1.strict (see _) (see _)).mp (E.point_lt.mpr (mono lh)))
  intro l h lh
  obtain ⟨_,_,_,_,_,s,c,m⟩ := sites l
  obtain ⟨_,_,_,_,_,t,d,n⟩ := sites h
  obtain ⟨_,u,r⟩ := a.leg l h lh
  exact (change_iff ⟨base.ord,proper.1⟩ (E.point_mem _) c d m r n).mp
    (act _ _ _ _ _ _ _ _ _ _ _ _ _ s t u)

end Ordinals
end InfinitaryCombinatorics.Constructible
