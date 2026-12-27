import MorassTwoRung

/-! # A horizontal arrow at a limit has an origin and a unique tail

An arrow whose target is strictly below the top comes from two
strict coordinates. Factoring its upper leg at any later stage gives
a representative there. When the two target coordinates have prescribed
predecessors, agreement forces precisely those predecessors.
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

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

theoremₛ UpperDiagram.rung_origin (ctx : UpperDiagram Z D N U H) (kh : M.mem k H)
    (lim : M.IsLimitOrdinal k) (pt : Pt_d U k w) (s : Leg_d D y w r) :
    ∃ i x z e, Rung_d D U i x z e k y w r := by
  obtain ⟨_,_,ck,wc⟩ := pt
  obtain ⟨i,_,a,_,_,x,z,e,ci,l,za,leg,xy,zw,im⟩ :=
    ((ctx.stages.row kh ck).limit lim).2.2.2 _ _ _ (.inr wc) s
  have strict : M.mem z a := by
    rcases za with rfl|h
    · have h := ((ctx.stages.row kh ck).map ci l).level_eq (.inl rfl) zw
        ((ctx.stages.row kh ck).map ci l).2.1.1
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ (h ▸ wc)).elim
    exact h
  exact ⟨_,_,_,_,leg,s,_,⟨l,leg.1,⟨_,_,ci,strict⟩,xy,zw⟩,im⟩

theoremₛ Rung_d.factor (v : Rung_d D U i x z e k h l s)
    (ctx : UpperDiagram Z D N U H) (kh : M.mem k H) (ij : M.mem i j) (jk : M.mem j k) :
    ∃ y w r, Rung_d D U i x z e j y w r ∧ Rung_d D U j y w r k h l s := by
  obtain ⟨leg,out,m,p,im⟩ := v
  obtain ⟨_,_,ci,za⟩ := p.2.2.1
  obtain ⟨_,_,cj⟩ := ctx.stages.1.cell (ctx.ord.transitive _ kh _ jk)
  obtain ⟨_,_,ck⟩ := ctx.stages.1.cell kh
  have row := ctx.stages.row kh ck
  obtain ⟨f,g,u,v,t⟩ := (row.triple ij jk ci).2 _ p.1
  have first := (ctx.stages.row (ctx.ord.transitive _ kh _ jk) cj).map ci u
  have oa := ctx.stages.ord (ctx.ord.transitive _ kh _ p.1.1) ci
  have xa := oa.transitive _ za _ leg.1
  obtain ⟨y,_,xy,yh⟩ := t.level first (row.map cj v) (row.map ci p.1) (.inr xa) p.2.2.2.1
  obtain ⟨w,_,zw,wl⟩ := t.level first (row.map cj v) (row.map ci p.1) (.inr za) p.2.2.2.2
  have wb := first.lt za zw
  obtain ⟨r,middle,a,b⟩ := t.image first (row.map cj v) (row.map ci p.1)
    (.inr za) (first.le (.inr xa) xy) (first.le (.inr za) zw) xy zw leg im oa
  exact ⟨y,w,r,⟨leg,middle,f,⟨u,leg.1,p.2.2.1,xy,zw⟩,a⟩,
    middle,out,g,⟨v,middle.1,⟨_,_,cj,wb⟩,yh,wl⟩,b⟩

theoremₛ Rung_d.at_later (v : Rung_d D U i x z e k h l s)
    (ctx : UpperDiagram Z D N U H) (kh : M.mem k H) (ij : M.mem i j)
    (rail : Rail_d U j y w k h l m) :
    ∃ r, Rung_d D U i x z e j y w r ∧ Rung_d D U j y w r k h l s ∧
      ∀ d, Rung_d D U j y w d k h l s → d = r := by
  obtain ⟨_,_,r,first,second⟩ := v.factor ctx kh ij rail.1.1
  obtain ⟨_,other,_⟩ := second.2.2
  obtain ⟨rfl,rfl⟩ := rail.source_eq ctx kh other
  exact ⟨r,first,second,fun _ p => p.injective ctx kh second⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
