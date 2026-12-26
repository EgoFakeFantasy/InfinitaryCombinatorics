import InfinitaryCombinatorics.Constructible.MorassTwoFinalRow
import InfinitaryCombinatorics.Constructible.MorassTwoProjection
import MorassTwoResetLaw

/-! # Completing a prescribed limit by native assembly

The existing assembly only needs room, repeatability and nonempty
lower rows. The ordinal of stages need not be a cardinal here.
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


namespace Drawing
theorem assemble_table {J : E.Axis.{u}} [OrderTop H.ToType] (C : Drawing E D H θ)
    {U A W K P T a G : M.Domain}
    (lim : M.IsLimitOrdinal (E.val J)) (top : M.IsLimitOrdinal (E.point (⊤ : H.ToType)))
    (atl : Atlas_d D U A (E.val J) (E.point (⊤ : H.ToType)))
    (n : NarrowLevels_d U (E.val J) (E.val H))
    (r : Repeated_d D U A (E.val J) (E.point (⊤ : H.ToType)) a)
    (bd : Space D (E.val H) W K)
    (last : LastTable D U A (E.val J) (E.point (⊤ : H.ToType)) K P T)
    (s : M.SuccessorOf G (E.val J)) : Stages_d D T G := by
  obtain ⟨S,B⟩ := (C.stages_iff (J := J) n).mp atl.1
  have room := B.room atl top r
  let _ := B.lifting
  let _ := B.separation
  let _ := C.preimages
  let _ := E.unbounded lim
  have table := B.terminal_table atl room bd last s
  exact ReadsFamily.write (C := C) (J := E.extend J s)
    (S := (B.coordAtlas atl).assemble room C.rows_nonempty) table

theorem end_iff {J : E.Axis.{u}} [OrderTop H.ToType] (C : Drawing E D H θ) {U A V T a : M.Domain}
    (view : Diagram_d V (E.val J)) :
    ProjectedEnd_d D U V A a (E.point (⊤ : H.ToType)) (E.val H) (E.val J) T ↔
    (∃ P, Append_d U a T (E.point (⊤ : H.ToType)) P) ∧
    Realizes_d D U A a (E.point (⊤ : H.ToType)) T ∧
    ∃ S : Stages C.native J.ToType, C.ReadsFamily T S.θ S.F ∧
      ∃ W : RowDomain E V J H, S.IsProjection W.diagram := by
  constructor
  · rintro ⟨add,st,n,p,r⟩
    obtain ⟨S,t⟩ := (C.stages_iff (J := J) n).mp st
    exact ⟨add,r,S,t,t.projection_iff.mp ⟨p,view⟩⟩
  rintro ⟨add,r,S,t,v⟩
  refine ⟨add,ReadsFamily.write (C := C) (J := J) (S := S) t,?_,(t.projection_iff.mpr v).1,r⟩
  intro i ij b B c
  obtain ⟨i,rfl⟩ := E.points ij
  exact (t.width c).symm ▸ E.point_mem (S.θ i)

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

theoremₛ PanelRow.extend_top (ctx : PanelRow Z D N U V H L θ R E A F J)
    (resets : ResetsAt_d V H) (jt : M.SuccessorOf J θ) (gh : M.SuccessorOf G H) :
    ∃ T, ProjectedEnd_d F U V A H θ J G T := by
  let Q : Coordinates M := ⟨Z⟩
  obtain ⟨W,K,bd⟩ := space Z F J
  obtain ⟨P,T,last⟩ := last_table Z F U A H θ K
  have lj := ctx.target_limit resets
  obtain ⟨_,a⟩ := lj.2.1
  obtain ⟨Y,o,t⟩ := label_space ctx.front
  obtain ⟨I,rfl⟩ := Q.axis_of_ordinal ctx.ord
  obtain ⟨X,rfl⟩ := Q.axis_of_ordinal ctx.target
  obtain ⟨Y',rfl⟩ := Q.axis_of_ordinal o
  let J' := Q.extend X jt
  let _ : OrderTop J'.ToType := Q.addTop X jt
  have rows : RowDomain Q F J' Y' := ⟨ctx.front,fun i => t _ (Q.point_mem i)⟩
  have n : NarrowLevels_d U (Q.val I) J := fun _ ih _ _ c => ctx.inside_target ih c
  have st := rows.picture.assemble_table (J := I) ctx.lim lj ctx.ready n
    (ctx.rooms resets a) bd last gh
  exact ⟨T,ctx.projected_end resets bd last gh st⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
