import CondenseSpan

/-! # Condensation at the first level and at successors

A bounded hull stays inside its predecessor. Otherwise the old part
is fully closed, so the lower collapse extends to the next level over
its range. The target height stays below the prescribed bound. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C L N E F P Q o G H J K O S γ δ η ξ i' x' y' k' a' b' c' d' p' q' r' s' t' z' w' m' v' G' : M.Domain}
open YesMetaZFC.SetTheory.Internal

variable {Z : M.Models ZF} {D₀ : Nat}

theoremₛ first_condenses (l : Layer_d (pairs Z) ω ω U L) :
    Condenses_d (pairs Z) ω ω U L := by
  intro X xu f
  have ux : M.MemberSubset U X := l.start.1.symm ▸ f.1
  obtain rfl := sub_eq Z xu ux
  obtain ⟨j,c⟩ := identity_collapse Z ω X L
  exact ⟨ω,X,L,j,sub_id _,l,c⟩

theoremₛ successor_condenses (hw : M.IsOmega ω) (l : Layer_d (pairs Z) ω γ P R)
    (ih : PriorCollapse Z ω γ) (d : M.mem δ γ) (u : Layer_d (pairs Z) ω δ U L)
    (step : Next_d U P) (srt : Sorted_d U L P R) : Condenses_d (pairs Z) ω γ P R := by
  intro Y yp cl
  obtain ⟨X,cut⟩ := slice_ex Z Y U
  obtain ⟨f,k⟩ := (floor_successor hw u step yp cut).mp cl
  rcases k with yu|⟨pre,sp⟩
  · exact collapse_bounded hw l ih cl d u yu
  obtain ⟨η,V,N,j,b,v,c⟩ := ih d u X cut.right f
  obtain ⟨ξ,Q,S,suc,q,n,t⟩ := v.after (hw.isOrdinal (ZF.modelsKP Z))
  have ext : Extension Z ω U L X V N j P Q Y :=
    ⟨c.chart hw u v cut.right f,pre,step,n,sp,cut⟩
  obtain ⟨F,g⟩ := ext.extend u v c srt t
  have eg := sub_lt Z v.ord b d l.ord
  refine ⟨ξ,Q,S,F,?_,q,g⟩
  exact fun x m => ((succ_iff Z suc x).mp m).elim (l.ord.transitive _ eg x) (fun e => e.symm ▸ eg)

end InfinitaryCombinatorics.Jensen.Fine
