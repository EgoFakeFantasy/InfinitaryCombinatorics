import MorassTwoSplitRecord

/-! # A single shift performed at the last successor

Keep the actual last split from the construction. The level map of
any single shift with the same critical point and image agrees with
that split on the entire original domain.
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

theoremₛ ActiveSplit_d.copy (p₀ : ActiveSplit_d D U k j x y m d)
    (ctx : UpperDiagram Z D N U H) (jh : M.mem j H)
    (low : Copies_d N D E) (up : Copies_d H U V) : ActiveSplit_d E V k j x y m d := by
  have cp : LowerCopy Z D E N := ⟨ctx.low.ord,low⟩
  obtain ⟨s,l,t,r,_,_,_,ck,cj,rt⟩ := p₀
  have kh := ctx.ord.transitive _ jh _ l.1
  have yn := ctx.bound _ kh _ _ ck
  exact ⟨s,up.leg jh l,low.leg yn t,cp.first (ctx.low.down yn t.1) r,
    _,_,_,(up _ kh _ _).mpr ck,(up _ jh _ _).mpr cj,
    cp.right yn (ctx.bound _ jh _ _ cj) ((ctx.stages.row jh cj).map ck l) rt⟩

theoremₛ LastPivot_d.copy (p₀ : LastPivot_d D U i j x y d)
    (ctx : UpperDiagram Z D N U H) (jh : M.mem j H)
    (low : Copies_d N D E) (up : Copies_d H U V) : LastPivot_d E V i j x y d := by
  obtain ⟨_,_,l,t⟩ := p₀
  exact ⟨_,_,l,t.copy ctx jh low up⟩

theoremₛ ActiveSplit_d.restrict (p₀ : ActiveSplit_d D U k j x y m d)
    (ctx : UpperDiagram Z D N U H) (jh : M.mem j H) (ik : M.mem i k)
    (step : SingleWitness_d D U i j x y n d)
    (site : Pt_d U i z) (zr : Level_d n z r) : Level_d m z r := by
  obtain ⟨_,_,ci,za⟩ := site
  obtain ⟨_,leg,_,_,_,_,_,ck,cj,rt⟩ := p₀
  obtain ⟨_,f,t⟩ := step.at_rows ctx jh ci cj
  obtain ⟨_,_,_,g,s,read⟩ := ctx.right_restrict jh ik ci ck cj leg rt
    (f.1.fn.bound_l t.2.1).1
  obtain rfl := t.unique s Z f.1 g.1 (ctx.stages.ord jh cj)
  exact read _ _ za (f.entry ((ctx.stages.row jh cj).map ci step.1) za zr)

end InfinitaryCombinatorics.Jensen.MorassTwo
