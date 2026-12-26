import MorassTwoAtlasAgreement

/-! # Width control from the source of an atlas

For a fixed target level y the contributions at an upper index i
come from at most one old level x. Its point action at that level
is independent of the choice of piece. This counts actual points
inside the model without a bound on the number of piece codes.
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


set_predicate AtPiece_d / morassTwoAtPiece_m (D U V θ y i v) in M :=
  ⟪∃ x p u, Piece_d(D,U,V,θ,i,x,y,p) ∧ Label_d(D,x,u) ∧ Point_d(p,x,u,v)⟫

namespace SourceAtlas
variable (ctx : SourceAtlas Z D N U H V θ)
include ctx

theoremₛ small_contribution (base : Base Z ω δ) (ih : M.mem i H)
    (low : NarrowLevels_d D N δ)
    (fromPiece : ∀ v, M.mem v X → AtPiece_d D U V θ y i v) :
    Few_d (pairs Z) δ X := by
  by_cases ne : ∃ v, M.mem v X
  · obtain ⟨v,hv⟩ := ne
    obtain ⟨x,p,_,m,⟨w,A,cx,_⟩,_⟩ := fromPiece _ hv
    have xn : M.mem x N := ctx.src ⟨i,x,y,p,ih,m⟩
    let ρ : Env M 2 := (⟨fun _ => p,fun _ => p⟩ : Env M 1) |>.push x
    let φ : BinarySchema 2 :=
      {code := closedₛ morassTwoPoint_m (.bound 3) (.bound 2) (.bound 1) .newest}
    have read a b : φ.denote ρ a b ↔ Point_d p x a b :=
      readₛ morassTwoPoint_sat_l Z.1 ..
    apply base.cover φ ρ (few_mem Z (low _ xn _ _ cx))
    · intro a aw Y cut
      apply base.one
      intro b d hb hd
      exact m.2.2.2.point_eq (.inl rfl) ⟨_,_,cx,aw⟩
        ((read _ _).mp ((cut _).mp hb).2) ((read _ _).mp ((cut _).mp hd).2)
    intro b h
    obtain ⟨z,q,u,n,l,t⟩ := fromPiece _ h
    obtain ⟨rfl,e⟩ := ctx.coincide ih n m
    obtain ⟨_,_,c,uw⟩ := l
    exact ⟨u,(ctx.old.diag.1.eq xn c cx).1 ▸ uw,(read _ _).mpr
      (e.2.1 _ _ _ (.inl rfl) ⟨_,_,c,uw⟩ t)⟩
  exact base.one fun _ _ h _ => (ne ⟨_,h⟩).elim

theoremₛ widths (base : Base Z ω δ) (hd : M.mem H δ)
    (low : NarrowLevels_d D N δ) (rows : GraphRows_d D θ) :
    NarrowLevels_d D θ δ := by
  intro y yt w A cy
  let ρ : Env M 5 := (⟨fun _ => D,fun _ => D⟩ : Env M 1)
    |>.push U |>.push V |>.push θ |>.push y
  let φ : BinarySchema 5 :=
    {code := closedₛ morassTwoAtPiece_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have read i v : φ.denote ρ i v ↔ AtPiece_d D U V θ y i v :=
    readₛ morassTwoAtPiece_sat_l Z.1 ..
  apply Few_d.below _ base.reg.isCardinal (rows.2 _ yt _ _ cy).1
  apply base.cover φ ρ (few_mem Z hd)
  · intro i ih X cut
    exact ctx.small_contribution (y := y) base ih low fun _ h =>
      (read _ _).mp ((cut _).mp h).2
  intro v vw
  obtain ⟨i,ih,t⟩ := ctx.data.2.2.2.1 _ yt _ ⟨_,_,cy,vw⟩
  exact ⟨i,ih,(read _ _).mpr t⟩

end SourceAtlas

end InfinitaryCombinatorics.Jensen.MorassTwo
