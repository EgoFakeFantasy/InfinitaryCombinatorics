import MorassTwoVerticalCodes

/-! # From compatible vertical squares to a column order guide

Pass from point actions to the rise relation along the actual terminal
ancestor path. Reflection on the image follows from the pullback square.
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

namespace VerticalMarks_d
variable (marks : VerticalMarks_d D U J P A δ) (line : Along Z D N U V H p)
  (trace : Traces_d P p) (codes₀ : VerticalCodes_d P A G)
include marks line trace codes₀

theoremₛ carry (a₀ : MarkSite_d P A i x σ f b) (a₁ : MarkSite_d P A j y β g c)
    (ij : M.mem i j) (u₀ : Cell_d G i l u) : ∃ v, Rise_d D U p i u j v ∧ Cell_d G j l v := by
  obtain ⟨_,⟨_,_,cx,af⟩,ab⟩ := marks.data a₀
  obtain ⟨_,⟨_,_,cy,_⟩,ac⟩ := marks.data a₁
  obtain ⟨t,at',mul,m,h,e,pg,q⟩ := marks.2.2.2.2 _ _ _ _ _ _ _ _ _ _ a₀ a₁ ij
  have ix := trace _ _ a₀.1
  have jy := trace _ _ a₁.1
  have ah := pg.arrow line.low (line.inside ix) (line.inside jy) cx cy
  obtain ⟨_,dl,du⟩ := (codes₀ _ _ _ _ _ a₀ _ _).mp u₀
  obtain ⟨_,dt⟩ := at'.get (af.fn.bound_l du).1
  obtain ⟨_,s⟩ := ac.get (at'.fn.bound_l dt).2
  obtain rfl := ab.eq dl (mul _ _ _ dt s)
  obtain ⟨_,uv⟩ := ah.get (af.fn.bound_l du).2
  have pt : Label_d D x u := ⟨_,_,cx,(af.fn.bound_l du).2⟩
  exact ⟨_,⟨x,y,m,ix,jy,e,pg.1,pt,pg.2.1 _ _ pt uv⟩,
    (codes₀ _ _ _ _ _ a₁ _ _).mpr ⟨_,s,q.1 _ _ _ _ du dt uv⟩⟩

theoremₛ pull (a₀ : MarkSite_d P A i x σ f b) (a₁ : MarkSite_d P A j y β g c)
    (step : Rise_d D U p i u j v) (v₀ : Cell_d G j l v) : Cell_d G i l u := by
  obtain ⟨_,⟨_,_,cx,_⟩,_⟩ := marks.data a₀
  obtain ⟨_,⟨_,_,cy,_⟩,_⟩ := marks.data a₁
  obtain ⟨_,_,mul,m,_,e,pg,q⟩ := marks.2.2.2.2 _ _ _ _ _ _ _ _ _ _ a₀ a₁ step.lt
  have ix := trace _ _ a₀.1
  have jy := trace _ _ a₁.1
  have ah := pg.arrow line.low (line.inside ix) (line.inside jy) cx cy
  obtain ⟨_,s,lab⟩ := step.src
  obtain rfl := line.path.eq ix s
  obtain ⟨_,uv⟩ := ah.get (line.low.point (line.inside ix) cx lab)
  obtain rfl := line.rise_eq step ⟨_,_,m,ix,jy,e,pg.1,lab,pg.2.1 _ _ lab uv⟩
  obtain ⟨_,dl,dv⟩ := (codes₀ _ _ _ _ _ a₁ _ _).mp v₀
  obtain ⟨_,du,db⟩ := q.2 _ _ _ uv dv
  exact (codes₀ _ _ _ _ _ a₀ _ _).mpr ⟨_,mul _ _ _ db dl,du⟩

theoremₛ guide (sub : M.MemberSubset J H) (cof : ∀ i, M.mem i H → ∃ j, M.mem j J ∧ M.mem i j) :
    ColumnLabels_d D U H p J δ G := by
  refine ⟨marks.1,sub,cof,?_,?_,?_⟩
  · intro i a l u h
    obtain ⟨_,_,_,_,s⟩ := marks.2.2.1 _ a
    obtain ⟨_,⟨_,_,c,af⟩,ab⟩ := marks.data s
    obtain ⟨_,dl,du⟩ := (codes₀ _ _ _ _ _ s _ _).mp h
    exact ⟨(ab.fn.bound_l dl).2,_,trace _ _ s.1,_,_,c,(af.fn.bound_l du).2⟩
  · intro i a l u r v h t
    obtain ⟨_,_,_,_,s⟩ := marks.2.2.1 _ a
    obtain ⟨_,⟨_,_,_,af⟩,ab⟩ := marks.data s
    obtain ⟨_,dl,du⟩ := (codes₀ _ _ _ _ _ s _ _).mp h
    obtain ⟨_,dr,dv⟩ := (codes₀ _ _ _ _ _ s _ _).mp t
    exact (ab.strict dl dr).symm.trans (af.strict du dv)
  intro i a j b ij l u h
  obtain ⟨_,_,_,_,s⟩ := marks.2.2.1 _ a
  obtain ⟨_,_,_,_,t⟩ := marks.2.2.1 _ b
  exact marks.carry line trace codes₀ s t ij h

end VerticalMarks_d

end InfinitaryCombinatorics.Jensen.MorassTwo
