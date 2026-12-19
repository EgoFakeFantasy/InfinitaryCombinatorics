import MorassHorizon

/-! # Restricting the ambient collapse at any earlier label

The image of a marked covering point and the collapse of its
intersection with the hull agree, including the label, the cut,
and the least parameter.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate LowerPoint_d / lowerPointMorass_m (ω A κ α X i) in M using I :=
  ⟪∃ V N D R F t p Y, FirstSpan_d(ω,A,κ,α,V,N,D,R,F,t) ∧
    Standard_d(ω,V,N,D,t,κ,p) ∧ V ∈ X ∧ Slice_d(X,V,Y) ∧
    SpanComparison_d(ω,κ,α,V,D,R,t,p,i,Y)⟫

theoremₛ lower_point_iff (H : Hierarchy Z ω A)
    (v : FirstSpan_d (pairs Z) ω A κ α V N D R F t)
    (std : Standard_d (pairs Z) ω V N D t κ p) (cut : Slice_d X V Y) :
    LowerPoint_d (pairs Z) ω A κ α X i ↔
      M.mem V X ∧ SpanComparison_d (pairs Z) ω κ α V D R t p i Y := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,l,g,vx,r,h⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := v.unique H l
    obtain rfl := std.unique (H.good v.1).well g
    obtain rfl := cut.unique Z r
    exact ⟨vx,h⟩
  rintro ⟨vx,h⟩
  exact ⟨_,_,_,_,_,_,_,_,v,std,vx,cut,h⟩

theoremₛ image_of_restriction (Z : M.Models ZF) (iso : Mc_iso_d X P j) (tp : M.TransitiveSet P)
    (cut : Slice_d X V Y) (tv : M.TransitiveSet V)
    (sub : M.MemberSubset α V) (e : Rd_entry_d α γ j) (f : Rd_entry_d V Q j)
    (small : Mc_iso_d Y G k) (tg : M.TransitiveSet G)
    (tr : OrdinalTrace_d k G α ξ) :
    G = Q ∧ ξ = γ ∧ ∀ x y, Rd_entry_d x y k ↔ M.mem x Y ∧ Rd_entry_d x y j := by
  obtain ⟨F,r,map⟩ := restrict_iso Z iso tp f cut
  obtain ⟨rfl,rfl⟩ := mc_map_unique_l (ZF.models_kpi_l Z)
    small.toMc_map_d r tg (Transitions.transitive_image iso tp f tv)
  refine ⟨rfl,?_,map⟩
  apply Z.1.eq_of_same_members
  intro y
  constructor
  · intro h
    obtain ⟨x,xa,_,xy⟩ := tr.back small h
    exact (iso.member _ _ _ _ ((map _ _).mp xy).2 e).mp xa
  intro m
  obtain ⟨x,xy⟩ := iso.onto _ (tp _ (iso.function.bound_l e).2 _ m)
  have xa := (iso.member _ _ _ _ xy e).mpr m
  have yx := (cut x).mpr ⟨(iso.function.bound_l xy).1,sub _ xa⟩
  exact (tr.2 _ _ ((map _ _).mpr ⟨yx,xy⟩)).mp xa

theoremₛ copies_of_restriction (iso : Mc_iso_d X P j) (e : Rd_entry_d V G j)
    (cut : Slice_d X V Y) (map : ∀ x y, Rd_entry_d x y k ↔ M.mem x Y ∧ Rd_entry_d x y j)
    (cp : Copies_d j H Q) (l : Slice_d H V D) (r : Slice_d Q G F) :
    Copies_d k D F := by
  constructor
  · intro x xd
    obtain ⟨y,yq,xy⟩ := cp.1 _ (l.left _ xd)
    have xv := l.right _ xd
    have yx := (cut _).mpr ⟨(iso.function.bound_l xy).1,xv⟩
    exact ⟨y,(r _).mpr ⟨yq,(iso.member _ _ _ _ xy e).mp xv⟩,(map _ _).mpr ⟨yx,xy⟩⟩
  intro y yf
  obtain ⟨x,xh,xy⟩ := cp.2 _ (r.left _ yf)
  have xv := (iso.member _ _ _ _ xy e).mpr (r.right _ yf)
  exact ⟨x,(l _).mpr ⟨xh,xv⟩,(map _ _).mpr
    ⟨(cut _).mpr ⟨(iso.function.bound_l xy).1,xv⟩,xy⟩⟩

end InfinitaryCombinatorics.Jensen.Morass
