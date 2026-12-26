import InfinitaryCombinatorics.Constructible.MorassTwoProjectedEnd
import MorassTwoSmallLiftLaw

/-! # Selection preserves the native family

Keep the very same stages and their embeddings. A selected
representative codes the original map by agreement on the
source. Thus every composition and limit diagram is preserved.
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
variable {M : Structure.{v}} {D : M.Domain}
variable {E : Coordinates M} {H θ : E.Axis.{u}}


namespace Drawing.ReadsFamily

variable {I : E.Axis.{u}} {C : Drawing E D H θ} {S : Stages C.native I.ToType}
variable {U V T Q P A a b : M.Domain}

theorem trim (r : C.ReadsFamily T S.θ S.F) (s : M.SuccessorOf (E.val I) a)
    (app : Append_d U a T b P) (old : Morass.Table_d U a) (w : TrimEnd_d D U a b T Q) :
    C.ReadsFamily Q S.θ S.F := by
  obtain ⟨_,add⟩ := w.1
  refine ⟨UpperAppend.table E.zf add old s,?_,r.positive,?_,?_⟩
  · intro i
    obtain ⟨_,c⟩ := r.cell i
    exact w.cells E.zf app s (E.point_mem i) c
  · intro i j m h
    exact r.get (w.sub E.zf app old s (E.point_mem j) h)
  intro i j f ij hf
  obtain ⟨_,ci⟩ := r.cell i
  obtain ⟨_,l,p⟩ := r.put ij hf
  obtain ⟨n,m,t⟩ := w.lift E.zf app s (E.point_mem j) ci l
  obtain ⟨_,_,q⟩ := r.get (w.sub E.zf app old s (E.point_mem j) m)
  obtain rfl := (p.equal_iff q).mp t
  exact ⟨n,m,q⟩

end Drawing.ReadsFamily

namespace Drawing
variable {I : E.Axis.{u}} {U V T Q A a b : M.Domain}

theorem trim_projection (C : Drawing E D H θ)
    (s : M.SuccessorOf (E.val I) a) (old : Morass.Table_d U a)
    (view : Diagram_d V (E.val I)) (w : TrimEnd_d D U a b T Q)
    (h : ProjectedEnd_d D U V A a b (E.val H) (E.val I) T) :
    Stages_d D Q (E.val I) ∧ Projects_d Q V (E.val I) := by
  obtain ⟨⟨_,app⟩,st,bd,p,_⟩ := h
  obtain ⟨S,r⟩ := (C.stages_iff (J := I) bd).mp st
  have t := r.trim s app old w
  exact ⟨t.write,(t.projection_iff.mpr (r.projection_iff.mp ⟨p,view⟩)).1⟩

end Drawing
end InfinitaryCombinatorics.Constructible

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


open InfinitaryCombinatorics.Constructible

theoremₛ TrimEnd_d.projects (w : TrimEnd_d D U H θ T S)
    (ctx : SourceAtlas Z D J U H A θ) (v : ProjectedEnd_d D U V A H θ J G T)
    (view : Diagram_d V G) (gh : M.SuccessorOf G H) : ProjectedEnd_d D U V A H θ J G S := by
  let E : Coordinates M := ⟨Z⟩
  obtain ⟨_,o,t⟩ := label_space ctx.old
  obtain ⟨X,rfl⟩ := E.axis_of_ordinal ctx.old.ord
  obtain ⟨Y,rfl⟩ := E.axis_of_ordinal o
  obtain ⟨I,rfl⟩ := E.axis_of_ordinal (KP.successor_isOrdinal (ZF.modelsKP Z) ctx.ord gh)
  have rows : RowDomain E D X Y := ⟨ctx.old,fun i => t _ (E.point_mem i)⟩
  obtain ⟨st,p⟩ := rows.picture.trim_projection (I := I) gh ctx.data.1.1 view w v
  obtain ⟨_,add⟩ := w.1
  obtain ⟨_,app⟩ := v.1
  have tj := v.2.2.1 _ gh.predecessor_mem _ _ app.last
  exact ⟨w.1,st,UpperAppend.narrow Z add gh ctx.bound tj,p,w.realizes v.2.2.2.2⟩

theoremₛ PanelRow.small_end (ctx : PanelRow Z D N U V H L θ R E A F J)
    (base : Base Z ω κ) (resets : ResetsAt_d V H) (jt : M.SuccessorOf J θ)
    (gh : M.SuccessorOf G H) (hk : M.mem H κ) (tk : M.mem θ κ)
    (small : NarrowLevels_d F J κ) (old : ∀ i, M.mem i H → Light_d (pairs Z) κ U i) :
    ∃ T, SmallEnd_d (pairs Z) κ F U V H θ J G A T := by
  obtain ⟨T,h⟩ := ctx.extend_top resets jt gh
  have lim := ctx.small base jt hk tk small old
  obtain ⟨S,p⟩ := h.trim Z base.choice ctx.ready.1
  have v := p.projects lim.toSourceAtlas h (ctx.successor_view gh) gh
  exact ⟨S,v,p.reduced,p.tower lim jt gh small h.2.2.2.2 v.2.1⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
