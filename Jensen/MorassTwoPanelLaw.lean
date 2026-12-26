import MorassTwoPanelUnique

/-! # Lifting the proper part of an ordinary projected limit

The statement concerns all levels strictly below the new endpoint.
It supplies the diagram, the atlas, the old cells and uniqueness
of the lower table. No terminal width or large path family is assumed.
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


set_predicate InducedLimit_d / morassTwoInducedLimit_m (D U V H θ R E A) in M :=
  ⟪ColumnRows_d(D,U,V,H,θ,R) ∧ PanelTable_d(D,U,V,H,θ,R,E) ∧
    PanelPieces_d(D,U,V,H,R,E,A) ∧ Diagram_d(E,θ) ∧ Atlas_d(E,U,A,H,θ) ∧
    (∀ y ∈ θ, ∀ x g, Leg_d(E,x,y,g) ↔ GeneratedLeg_d(D,U,V,H,R,x,y,g)) ∧
    ∀ y, OldLevel_d(U,H,y) → ∀ w B, Cell_d(E,y,w,B) ↔ Cell_d(D,y,w,B)⟫

set_predicate PanelLaw_d / morassTwoPanelLaw_m () in M :=
  ⟪∀ D N U V H L θ, ProjectionAt_d(D,N,U,V,H,L,θ) →
    ((∃ R E A, InducedLimit_d(D,U,V,H,θ,R,E,A)) ↔ AllMin_d(D,U,V,H,θ)) ∧
    ∀ R S E F, ColumnRows_d(D,U,V,H,θ,R) → ColumnRows_d(D,U,V,H,θ,S) →
      PanelTable_d(D,U,V,H,θ,R,E) → PanelTable_d(D,U,V,H,θ,S,F) →
      Copies_d(θ,R,S) ∧ Copies_d(θ,E,F)⟫

set_predicate BoundedPanelLaw_d / morassTwoBoundedPanelLaw_m () in M :=
  ⟪∀ ω D N U V H L θ, Formula.satisfies_isOmega_iff(ω) → BoundedOmega_d(ω,H) →
    ProjectionAt_d(D,N,U,V,H,L,θ) → ∃ R E A, InducedLimit_d(D,U,V,H,θ,R,E,A)⟫

namespace LimitProjection
variable (ctx : LimitProjection Z D N U V H L θ)
include ctx

theoremₛ induce (rows : ColumnRows_d D U V H θ R) :
    ∃ E A, InducedLimit_d D U V H θ R E A := by
  have c : RankedLimit Z D N U V H L θ R := ⟨ctx,rows⟩
  obtain ⟨E,A,t,p,d,a₀⟩ := c.realize
  have r : PanelLimit Z D N U V H L θ R E := ⟨c,t⟩
  exact ⟨E,A,rows,t,p,d,a₀,fun _ yt _ _ => r.leg_iff yt,fun _ o _ _ => r.previous o⟩

theoremₛ induce_iff : (∃ R E A, InducedLimit_d D U V H θ R E A) ↔ AllMin_d D U V H θ := by
  refine ⟨fun ⟨R,_,_,p⟩ => ctx.rows_iff.mp ⟨R,p.1⟩,?_⟩
  intro least
  obtain ⟨R,c⟩ := ctx.assemble least
  exact ⟨R,ctx.induce c⟩

theoremₛ induce_bounded (choice : M.Models ZFC) (hw : M.IsOmega ω)
    (bound : BoundedOmega_d ω H) : ∃ R E A, InducedLimit_d D U V H θ R E A := by
  obtain ⟨R,c⟩ := ctx.rows choice hw bound
  exact ⟨R,ctx.induce c⟩

theoremₛ induce_regular (base : Base Z ω H) :
    ∃ R E A, InducedLimit_d D U V H θ R E A :=
  ctx.induce_bounded base.1 base.2 (bounded_omega base)

end LimitProjection

def panelLaw : Sentence := ⟨morassTwoPanelLaw_m,morassTwoPanelLaw_m_freeClosed⟩

def boundedPanelLaw : Sentence :=
  ⟨morassTwoBoundedPanelLaw_m,morassTwoBoundedPanelLaw_m_freeClosed⟩

theoremₛ panelLaw_models (Z : M.Models ZF) : M.SatisfiesSentence panelLaw := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoPanelLaw_sat_l Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro D N U V H L θ h
  have c := (projectionAt_iff Z).mp h
  refine ⟨c.induce_iff,?_⟩
  intro R S E F l r t q
  have g : PanelLimit Z D N U V H L θ R E := ⟨⟨c,l⟩,t⟩
  exact ⟨c.same_rows l r,g.unique ⟨⟨c,r⟩,q⟩⟩

theoremₛ panelLaw_derives : Derives ZF panelLaw :=
  of_models .extensionality fun _ => panelLaw_models

theoremₛ panelLaw_in_L_derives : Derives ZF (inL panelLaw) :=
  in_L _ fun _ h => panelLaw_models (lZF h)

theoremₛ boundedPanelLaw_models (h : M.Models ZFC) : M.SatisfiesSentence boundedPanelLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoBoundedPanelLaw_sat_l Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω D N U V H L θ w b g
  exact ((projectionAt_iff Z).mp g).induce_bounded h w b

theoremₛ boundedPanelLaw_derives : Derives ZFC boundedPanelLaw :=
  of_models (.zf .extensionality) fun _ => boundedPanelLaw_models

theoremₛ boundedPanelLaw_in_L_derives : Derives ZF (inL boundedPanelLaw) :=
  in_L _ fun _ h => boundedPanelLaw_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
