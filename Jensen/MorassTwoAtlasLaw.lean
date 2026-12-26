import MorassTwoAtlasFork

/-! # Recognizing the lower diagram at an upper limit

Only the bounded sources are assumed to satisfy the morass laws.
In the presence of a directed covering atlas, being an ordinal
table of functions is equivalent to being a full lower diagram.
The atlas hypothesis includes preservation of the critical points.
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


theoremₛ graph_rows (d : Diagram_d D θ) : GraphRows_d D θ :=
  ⟨d.1,fun _ yt _ _ c =>
    ⟨(d.row yt c).1,fun _ xy _ _ _ q m => ((d.row yt c).map xy q m).fn⟩⟩

namespace SourceAtlas
variable (ctx : SourceAtlas Z D N U H V θ)
include ctx

theoremₛ triangle (rows : GraphRows_d D θ) (zt : M.mem z θ)
    (xy : M.mem x y) (yz : M.mem y z) (cy : Cell_d D y v B) (cz : Cell_d D z w C) :
    Triangle_d x y B C := by
  have yt := ctx.target.transitive _ zt _ yz
  constructor
  · intro f g f' g'
    obtain ⟨h,q,r⟩ := ctx.compose zt (x := x) (y := y) (f := f) (g := g)
      ⟨xy,_,_,cy,f'⟩ ⟨yz,_,_,cz,g'⟩
    exact ⟨_,rows.entry zt cz q,r⟩
  intro h h'
  have xz := (ctx.target.mem zt).transitive _ yz _ xy
  obtain ⟨f,g,p,q,r⟩ := ctx.factor zt xy yz (f := h) ⟨xz,_,_,cz,h'⟩
  exact ⟨_,_,rows.entry yt cy p,rows.entry zt cz q,r⟩

theoremₛ diagram (rows : GraphRows_d D θ) : Diagram_d D θ := by
  refine ⟨rows.1,?_⟩
  intro y yt w B cy
  obtain ⟨_,l⟩ := ctx.nonempty yt
  refine ⟨(rows.2 _ yt _ _ cy).1,⟨_,rows.lab yt cy l⟩,?_,?_,?_,?_,?_,?_⟩
  · intro empty
    obtain ⟨p,_⟩ := ctx.level yt
    have yn : M.mem y N := by
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (ctx.target.mem yt)
          (ctx.ord_src p) with eq|m|m
      · exact eq.symm ▸ ctx.src p
      · exact ctx.old.down (ctx.src p) m
      exact (empty _ m).elim
    exact (ctx.old.row yn cy).2.2.1 empty
  · exact fun _ xy _ _ cx _ v => ctx.arrow_order rows yt cx cy ⟨xy,_,_,cy,v⟩
  · exact fun _ ky _ _ ck _ ik => ctx.triangle rows yt ik ky ck cy
  · exact fun _ _ _ _ cx s => ctx.fork rows yt s cx cy
  · intro lim x xy f g l m
    exact (ctx.directed yt lim (u := x) (f := f) (g := g)
      ⟨xy,_,_,cy,l⟩ ⟨xy,_,_,cy,m⟩).at_cell ctx.target rows.1 yt cy
  intro x xy a aw
  obtain ⟨_,_,f,h⟩ := ctx.reaches yt xy (b := a) ⟨_,_,cy,aw⟩
  exact ⟨x,xy,_,_,rows.entry yt cy f,h⟩

theoremₛ diagram_iff : Diagram_d D θ ↔ GraphRows_d D θ :=
  ⟨graph_rows,ctx.diagram⟩

end SourceAtlas

set_predicate AtlasLaw_d / morassTwoAtlasLaw_m () in M :=
  ⟪∀ D N U H V θ, Formula.satisfies_isOrdinal_iff(N) → Diagram_d(D,N) →
    Formula.satisfies_isOrdinal_iff(H) → Formula.satisfies_isOrdinal_iff(θ) →
    NarrowLevels_d(U,H,N) → Atlas_d(D,U,V,H,θ) →
    (Diagram_d(D,θ) ↔ GraphRows_d(D,θ))⟫

def atlasLaw : Sentence := ⟨morassTwoAtlasLaw_m,morassTwoAtlasLaw_m_freeClosed⟩

theoremₛ atlasLaw_models (Z : M.Models ZF) : M.SatisfiesSentence atlasLaw := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoAtlasLaw_sat_l Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro D N U H V θ o d h t b s
  exact (show SourceAtlas Z D N U H V θ from ⟨⟨o,d⟩,h,t,b,s⟩).diagram_iff

theoremₛ atlasLaw_derives : Derives ZF atlasLaw :=
  of_models .extensionality fun _ => atlasLaw_models

theoremₛ atlasLaw_in_L_derives : Derives ZF (inL atlasLaw) :=
  in_L _ fun _ h => atlasLaw_models (lZF h)

end InfinitaryCombinatorics.Jensen.MorassTwo
