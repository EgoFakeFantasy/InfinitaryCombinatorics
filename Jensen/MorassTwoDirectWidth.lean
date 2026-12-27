import MorassTwoZeroPlan
import MorassTwoMarkCriterion
import MorassTwoRealizes

/-! # The direct horizontal end and its width

A direct union at a limit of its own width has exactly that width.
For the atlas induced by a projection at κ, the previous bounds put
every proper horizontal width below κ⁺. This determines the size of
the direct union and keeps it distinct from a large path completion.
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


theoremₛ index_le_width (st : Stage Z D H) (jh : M.mem j H) (cj : Cell_d D j w A) :
    Le_d j w := by
  obtainₛ X, read := ⟪k ∈ H | ∃ u ∈ k, ∃ B, Cell_d(D,k,u,B)⟫
  apply Classical.byContradiction
  intro bad
  have wj := Le_d.lt_of_not_rev Z (st.row jh cj).1 (st.ord.mem jh) bad
  obtain ⟨k,m,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨j,(read _).mpr ⟨jh,_,wj,_,cj⟩⟩
  obtain ⟨kh,u,uk,_,ck⟩ := (read _).mp m
  have uh := st.down kh uk
  obtain ⟨_,_,cu⟩ := st.cell uh
  exact min u ((read _).mpr ⟨uh,_,Initial.grow st kh uk cu ck,_,cu⟩) uk

theoremₛ DirectLower_d.width (p : DirectLower_d E θ F) (st : Stage Z F J)
    (tj : M.mem θ J) (lim : M.IsLimitOrdinal θ) (n : NarrowLevels_d E θ θ) :
    ∃ B, Cell_d F θ θ B := by
  obtain ⟨w,B,c⟩ := st.cell tj
  have ow := (st.row tj c).1
  have le : Le_d w θ := by
    apply Le_d.of_sub Z ow lim.1
    intro x xw
    obtain ⟨i,it⟩ := lim.2.1
    obtain ⟨_,f,m,e⟩ := st.reaches tj _ it x ⟨_,_,c,xw⟩
    obtain ⟨j,jt,l⟩ := p.old Z lim.1 m
    obtain ⟨_,_,a,b⟩ := (st.bounds (st.down tj jt) l e).2
    exact lim.1.transitive _ (n _ jt _ _ (((p.copy Z lim.1).same _ jt _ _).mp a)) _ b
  exact ⟨B,le.antisymm Z lim.1 (index_le_width st tj c) ▸ c⟩

theoremₛ AtTop.panel_bounds (ctx : AtTop Z κ θ D U V L)
    (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (t : InducedLimit_d D U V κ θ R E A) :
    Copies_d κ D E ∧ Low_d κ E ∧ NarrowLevels_d E θ θ := by
  obtain ⟨kt,next⟩ := base.next ht
  have c : PanelLimit Z D κ U V κ L θ R E := ⟨⟨ctx.toLimitProjection,t.1⟩,t.2.1⟩
  have copy := c.copies ctx.cofinal
  have st : Stage Z E κ := c.old_stage base.ord fun _ => ⟨ctx.cofinal.2 _,fun e => c.old_bound e⟩
  have low : Low_d κ E := fun _ ik _ _ e => ctx.lowRows _ ik _ _ ((copy _ ik _ _).mp e)
  have a : SourceAtlas Z E κ U κ A θ := ⟨st,base.ord,ht.1,ctx.bound,t.2.2.2.2.1⟩
  exact ⟨copy,low,a.widths next kt (fun _ ik _ _ e =>
    ht.1.transitive _ kt _ (low _ ik _ _ e)) c.rows⟩

theoremₛ AtTop.upper (ctx : AtTop Z κ θ D U V L)
    (gh : M.SuccessorOf G κ) (end' : ProjectedEnd_d F U V A κ θ J G T) :
    Upper_d (pairs Z) κ θ F T := by
  obtain ⟨⟨P,add⟩,st,_⟩ := end'
  exact ⟨⟨G,gh,st⟩,fun _ ik _ _ ci => ctx.bound _ ik _ _ ((add.1 _ ik _ _).mp ci),
    fun _ ik _ _ ci => ctx.light _ ik _ _ ((add.1 _ ik _ _).mp ci),P,
    (add.2 _ _).mpr ⟨rfl,rfl⟩⟩

theoremₛ AtTop.direct (ctx : AtTop Z κ θ D U V L)
    (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (jt : M.SuccessorOf J θ) (gh : M.SuccessorOf G κ)
    (lift : ResetLift_d D U V κ θ J G R E A F T) :
    System_d (pairs Z) κ θ θ F T := by
  obtain ⟨t,row,d,out⟩ := lift
  obtain ⟨_,low,n⟩ := ctx.panel_bounds base ht t
  have cp := (row.copy Z ht.1).same
  have st : Stage Z F J := ⟨KP.successor_isOrdinal (ZF.modelsKP Z) ht.1 jt,d⟩
  obtain ⟨kt,next⟩ := base.next ht
  obtain ⟨_,last⟩ := row.width st jt.predecessor_mem next.lim n
  exact ⟨d.simplified next jt (fun _ it _ _ ci => n _ it _ _ ((cp _ it _ _).mp ci)) last,
    fun _ ik _ _ ci => low _ ik _ _ ((cp _ (ht.1.transitive _ kt _ ik) _ _).mp ci),
    ctx.upper gh out⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
