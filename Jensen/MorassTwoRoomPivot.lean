import MorassTwoAmalgamLaw

/-! # Reaching a chosen row including the old endpoint

If the chosen row is the endpoint, a left embedding already
carries the whole entrance before the new split. For a strictly
earlier row follow a fixed prefix by the new right branch.
-/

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

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

set_predicate RoomPivot_d / morassTwoRoomPivot_m (D U h a i k b l m) in M :=
  ⟪∃ j g, ((Same_d(i,a) ∧ Same_d(j,k)) ∨ (i ∈ a ∧ Same_d(j,l))) ∧
    Leg_d(U,h,j,g) ∧ CarriesAt_d(D,a,g,i,b,m)⟫

theoremₛ UpperDiagram.room_pivot (ctx : UpperDiagram Z D N U H)
    (lh : M.mem l H) (hk : M.mem h k) (ch : Cell_d U h a A) (ck : Cell_d U k b B)
    (cl : Cell_d U l c C) (ia : Le_d i a) (leg : Leg_d D i b m)
    (step : Leg_d U k l n) (right : Right_d D b c i n) (first : First_d D i m n) :
    RoomPivot_d D U h a i k b l m := by
  have kh := ctx.ord.transitive _ lh _ step.1
  have bn := ctx.bound _ kh _ _ ck
  have left := ctx.spans _ kh _ hk _ _ _ _ ch ck
  rcases ia with rfl|ia
  · obtain ⟨g,p,e⟩ := left.2 _ leg
    have em := (ctx.stages.row kh ck).map ch p
    have piv : Pivot_d D _ g _ b m := ⟨.inl rfl,em.2.1.1,e⟩
    exact ⟨k,g,.inl ⟨rfl,rfl⟩,p,piv.carries ctx.low bn
      (ctx.stages.ord (ctx.ord.transitive _ kh _ hk) ch) em⟩
  obtain ⟨_,g,_,_,p,_,q⟩ := ((ctx.stages.row lh cl).common_entrance ctx.low bn hk
    step.1 ch left step right ia leg first).1
  exact ⟨l,g,.inr ⟨ia,rfl⟩,p,q⟩

theoremₛ Tower_d.past_endpoint (src : Tower_d (pairs Z) κ D N U H h a)
    (base : Base Z ω κ) :
    ∃ E K T L k b, M.mem h k ∧ Tower_d (pairs Z) κ E K T L k b ∧
      Keeps_d D U h E T ∧ M.mem a b := by
  obtain ⟨k,kk,hk⟩ := base.lim.2.2 _ ((src.at_index base.ord).small base.ord)
  obtain ⟨E,T,d,p,_⟩ := src.extend_all base κ
  have b := d.tower base.ord kk
  obtain ⟨_,_,ck⟩ := b.last
  obtain ⟨_,_,mid,sp⟩ := b.top ck
  obtain ⟨_,e⟩ := src.2.2.2.2.2.2.2.1
  have ch := (p.1 _ (.inl rfl) _ _).mpr e
  exact ⟨E,_,T,_,k,_,hk,mid,p,
    (sp _ mid.2.2.2.2.2.1.predecessor_mem _ hk _ _ _ _ ch ck).1⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
