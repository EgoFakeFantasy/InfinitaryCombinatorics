import MorassTwoTowerUnion

/-! # Heights of tower unions

The supremum of old endpoints is small at each proper
limit by regularity. At length κ the supremum is exactly κ, since a
strictly increasing internal sequence dominates the identity.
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


set_predicate UnderRow_d / morassTwoUnderRow_m (T j x) in M :=
  ⟪∃ a A, Cell_d(T,j,a,A) ∧ x ∈ a⟫

theoremₛ Spans_d.dominates (p : Spans_d E T H) (Z : M.Models ZF) (oh : M.IsOrdinal H)
    (st : Stages_d E T H) (jh : M.mem j H) (c : Cell_d T j a A) : Le_d j a := by
  obtainₛ X, read := ⟪i ∈ H | ∃ b B, Cell_d(T,i,b,B) ∧ b ∈ i⟫
  apply Classical.byContradiction
  intro bad
  have aj := Le_d.lt_of_not_rev Z (st.ord jh c) (oh.mem jh) bad
  obtain ⟨i,m,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨j,(read _).mpr ⟨jh,_,_,c,aj⟩⟩
  obtain ⟨ih,b,B,ci,bi⟩ := (read _).mp m
  have bh := oh.transitive _ ih _ bi
  obtain ⟨x,V,cb⟩ := st.1.cell bh
  exact min b ((read _).mpr ⟨bh,x,V,cb,(p _ ih _ bi _ _ _ _ cb ci).1⟩) bi

theoremₛ CofinalRows_d.small (c : CofinalRows_d T H θ) (base : Base Z ω κ)
    (tab : Morass.Table_d T H) (hk : M.mem H κ) (ot : M.IsOrdinal θ)
    (n : NarrowLevels_d T H κ) : M.mem θ κ := by
  let ρ : Env M 1 := ⟨fun _ => T,fun _ => T⟩
  let φ : BinarySchema 1 := {code := closedₛ morassTwoUnderRow_m (.bound 2) (.bound 1) .newest}
  have read i x : φ.denote ρ i x ↔ UnderRow_d T i x :=
    readₛ morassTwoUnderRow_sat_l Z.1 ..
  apply Few_d.below _ base.reg.isCardinal ot
  apply base.cover φ ρ (few_mem Z hk)
  · intro i ih Y cut
    obtain ⟨a,A,ci⟩ := tab.cell ih
    apply (few_mem Z (n _ ih _ _ ci)).sub
    intro x m
    obtain ⟨_,_,t,l⟩ := (read _ _).mp ((cut _).mp m).2
    exact (tab.eq ih t ci).1 ▸ l
  intro x xt
  obtain ⟨i,ih,q⟩ := c.2 _ xt
  exact ⟨i,ih,(read _ _).mpr q⟩

namespace TowerUnion
variable (ctx : TowerUnion Z κ R H E T)
include ctx

theoremₛ heights (ok : M.IsOrdinal κ) :
    ∃ θ, M.IsLimitOrdinal θ ∧ Le_d θ κ ∧ CofinalRows_d T H θ := by
  obtainₛ θ, cut := ⟪x ∈ κ | ∃ j ∈ H, UnderRow_d(T,j,x)⟫
  have read x : M.mem x θ ↔ ∃ j, M.mem j H ∧ UnderRow_d T j x := by
    refine (cut _).trans ⟨And.right,fun m => ⟨?_,m⟩⟩
    obtain ⟨j,jh,_,_,c,t⟩ := m
    exact ok.transitive _ (ctx.endpoint jh c) _ t
  have st := ctx.stages ok
  have sp := ctx.spans ok
  have tr : M.TransitiveSet θ := by
    intro x xt y yx
    obtain ⟨j,jh,_,_,c,t⟩ := (read x).mp xt
    exact (read _).mpr ⟨j,jh,_,_,c,(st.ord jh c).transitive _ t _ yx⟩
  have ot := KP.ordinal_of_transitive_l (ZF.modelsKP Z) tr
    (fun x m => ok.mem ((cut _).mp m).1)
  have sub : M.MemberSubset θ κ := fun _ m => ((cut _).mp m).1
  have n : NarrowLevels_d T H θ := by
    intro i ih a A c
    obtain ⟨j,jh,ij⟩ := ctx.lim.2.2 _ ih
    obtain ⟨_,_,cj⟩ := ctx.table.cell jh
    exact (read _).mpr ⟨j,jh,_,_,cj,(sp _ jh _ ij _ _ _ _ c cj).1⟩
  refine ⟨θ,⟨ot,?_,?_⟩,Le_d.of_sub Z ot ok sub,n,fun _ m => (read _).mp m⟩
  · obtain ⟨i,ih⟩ := ctx.lim.2.1
    obtain ⟨_,_,ci⟩ := ctx.table.cell ih
    exact ⟨_,n _ ih _ _ ci⟩
  intro x xt
  obtain ⟨i,ih,_,_,ci,m⟩ := (read x).mp xt
  exact ⟨_,n _ ih _ _ ci,m⟩

theoremₛ full_height (ok : M.IsOrdinal κ) (same : H = κ) : CofinalRows_d T H κ := by
  subst H
  have st := ctx.stages ok
  refine ⟨fun _ m _ _ c => ctx.endpoint m c,?_⟩
  intro x xk
  obtain ⟨j,jk,xj⟩ := ctx.lim.2.2 x xk
  obtain ⟨_,_,c⟩ := ctx.table.cell jk
  exact ⟨j,jk,_,_,c,((ctx.spans ok).dominates Z ok st jk c).below (st.ord jk c) xj⟩

end TowerUnion

end InfinitaryCombinatorics.Jensen.MorassTwo
