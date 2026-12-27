import MorassTwoTwinGaps
import MorassTwoRigidOld

/-! # A common upper leg with two prescribed moves

Take the vertical product of the two actual legs. The second one is the
identity through the earlier image, including its entire point action.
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

set_predicate TwinLeg_d / morassTwoTwinLeg_m (D U i k x y z w m n e d) in M :=
  ⟪Leg_d(U,i,k,e) ∧ First_d(D,x,d,e) ∧
    ∃ a A c C h, Cell_d(U,i,a,A) ∧ Cell_d(U,k,c,C) ∧ LevelMap_d(a,c,e,h) ∧
      TwinGap_d(h,x,y,z,w) ∧ Vertical_d(D,a,m,n,e)⟫

theoremₛ SingleWitness_d.join (p₀ : SingleWitness_d D U i j x y m d)
    (p₁ : SingleWitness_d D U j k r w n t)
    (ctx : UpperDiagram Z D N U H) (kh : M.mem k H)
    (xz : M.mem x z) (za : Pt_d U i z) (zr : Level_d m z r) :
    ∃ e, TwinLeg_d D U i k x y z w m n e d := by
  obtain ⟨_,_,ci,z₀⟩ := za
  have jh := ctx.ord.transitive _ kh _ p₁.1.1
  have ih := ctx.ord.transitive _ jh _ p₀.1.1
  obtain ⟨_,_,cj⟩ := ctx.stages.1.cell jh
  obtain ⟨_,_,ck⟩ := ctx.stages.1.cell kh
  obtain ⟨_,f,u⟩ := p₀.at_rows ctx jh ci cj
  obtain ⟨_,g,v⟩ := p₁.at_rows ctx kh cj ck
  have em := (ctx.stages.row jh cj).map ci p₀.1
  have fr := f.entry em z₀ zr
  have yr := (f.1.strict u.2.1 fr).mp xz
  have yb := (f.1.fn.bound_l u.2.1).2
  have locked := ((ctx.spans _ kh _ p₁.1.1 _ _ _ _ cj ck).old ctx.low
    (ctx.bound _ kh _ _ ck) ctx.stages ctx.ord kh cj ck p₁.1 yb yb (g.level (v.1 _ yr))).2
  have row := ctx.stages.row kh ck
  obtain ⟨e,l,mul⟩ := (row.triple p₀.1.1 p₁.1.1 ci).1 _ _ p₀.1 p₁.1
  have ee := row.map ci l
  have oa := ctx.stages.ord ih ci
  have oc := ctx.stages.ord kh ck
  obtain ⟨_,h⟩ := ee.level_map Z oa oc
  have gap := u.double v Z oa (ctx.stages.ord jh cj) oc f.1 g.1 h.1
    (f.product g h ee mul) xz p₀.2.1.1 fr p₁.2.1.1
  refine ⟨e,l,?_,_,_,_,_,_,ci,ck,h,gap,mul⟩
  intro a b la ab
  have xa := (f.1.fn.bound_l u.2.1).1
  have xy := f.level u.2.1
  have q := p₀.2.2.1 _ _ la ab
  exact mul.2.1 _ _ _ _ _ (.inr xa) la xy q
    (locked.2.1 _ _ (.inl rfl) (em.label (.inr xa) xy la q))

end InfinitaryCombinatorics.Jensen.MorassTwo
