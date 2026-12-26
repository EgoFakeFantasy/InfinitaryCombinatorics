import MorassTwoAtlas
import MorassGather

/-! # A set of codes for bounded operations on embeddings

The bound is internal to a model of ZF. It contains all inputs and outputs
needed to form graphs by separation, including the nested Kuratowski keys.
The diagrams themselves need not be transitive and need no outside rank bound.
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


theoremₛ Parts_d.unique (a : Parts_d m L P T) (b : Parts_d m A B C) :
    L = A ∧ P = B ∧ T = C := by
  obtain ⟨_,s,t⟩ := a
  obtain ⟨_,u,v⟩ := b
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M s u
  exact ⟨rfl,kpair_injective_l M t v⟩

theoremₛ Parts_d.level (a : Parts_d m L P T) : Level_d m i j ↔ Rd_entry_d i j L := by
  refine ⟨?_,fun e => ⟨_,_,_,a,e⟩⟩
  rintro ⟨_,_,_,b,e⟩
  obtain ⟨rfl,rfl,rfl⟩ := a.unique b
  exact e

theoremₛ Parts_d.point (a : Parts_d m L P T) (Z : M.Models ZF) (k : KPair_d M z i x) :
    Point_d m i x y ↔ Rd_entry_d z y P := by
  refine ⟨?_,fun e => ⟨_,_,_,_,a,k,e⟩⟩
  rintro ⟨_,_,_,_,b,h,e⟩
  obtain ⟨rfl,rfl,rfl⟩ := a.unique b
  obtain rfl := kpair_unique_l M Z.1 k h
  exact e

theoremₛ Parts_d.image (a : Parts_d m L P T) (Z : M.Models ZF) (k : Rd_triple_d z i j e) :
    Image_d m i j e t ↔ Rd_entry_d z t T := by
  constructor
  · rintro ⟨_,_,_,_,_,b,h,l,r⟩
    obtain ⟨rfl,rfl,rfl⟩ := a.unique b
    obtain rfl := pn_triple_unique_l Z.1 k ⟨_,h,l⟩
    exact r
  obtain ⟨_,h,l⟩ := k
  exact fun r => ⟨_,_,_,_,_,a,h,l,r⟩

/-- A binary relation presented by paired entries inside W × W. -/
def OnSquare (W G : M.Domain) : Prop :=
  Fine.Graph_d G ∧ ∀ i j, Rd_entry_d i j G → M.mem i W ∧ M.mem j W

/-- W supplies the keys and values. K contains the packed codes. -/
structure Space (D H W K : M.Domain) : Prop where
  level : M.MemberSubset H W
  label : ∀ i x, Label_d D i x → M.mem x W
  arrow : ∀ i j e, Leg_d D i j e → M.mem e W
  pair : ∀ i x z, M.mem i H → Label_d D i x → KPair_d M z i x → M.mem z W
  triple : ∀ i j e z, M.mem i H → M.mem j H → Leg_d D i j e →
    Rd_triple_d z i j e → M.mem z W
  pack : ∀ L P T, OnSquare W L → OnSquare W P → OnSquare W T →
    ∃ m, M.mem m K ∧ Parts_d m L P T

theoremₛ pool (Z : M.Models ZF) (W : M.Domain) :
    ∃ K, ∀ L P T, OnSquare W L → OnSquare W P → OnSquare W T →
      ∃ m, M.mem m K ∧ Parts_d m L P T := by
  let I := pairs Z
  obtainₛ C, cart := ⟪W × W⟫ using I
  obtainₛ F, pow := ⟪𝒫(C)⟫
  obtainₛ A, prod := ⟪F × F⟫ using I
  obtainₛ K, pack := ⟪F × A⟫ using I
  have inside {G} (g : OnSquare W G) : M.mem G F := by
    apply (pow G).mpr
    intro t m
    obtain ⟨i,j,p⟩ := g.1 _ m
    obtain ⟨iw,jw⟩ := g.2 _ _ ⟨_,p,m⟩
    exact (cart _).mpr ⟨i,iw,j,jw,p⟩
  refine ⟨K,?_⟩
  intro L P T l p t
  obtain ⟨z,v⟩ := I.total P T
  obtain ⟨m,u⟩ := I.total L z
  have za := (prod _).mpr ⟨P,inside p,T,inside t,v⟩
  exact ⟨m,(pack _).mpr ⟨L,inside l,z,za,u⟩,z,u,v⟩

theoremₛ space (Z : M.Models ZF) (D H : M.Domain) : ∃ W K, Space D H W K := by
  let I := pairs Z
  obtain ⟨U,sub⟩ := gather_bound Z D
  obtainₛ A, a := ⟪⋃U⟫
  obtainₛ B, b := ⟪⋃A⟫
  obtainₛ X, x := ⟪H ∪ U⟫
  obtainₛ C, c := ⟪X ∪ B⟫
  obtainₛ O, o := ⟪C × C⟫ using I
  obtainₛ Q, q := ⟪C × O⟫ using I
  obtainₛ R, r := ⟪C ∪ O⟫
  obtainₛ W, w := ⟪R ∪ Q⟫
  obtain ⟨K,pack⟩ := pool Z W
  have lv : M.MemberSubset H C := fun _ t => (c _).mpr (.inl ((x _).mpr (.inl t)))
  have lb {i y} (l : Label_d D i y) : M.mem y C := by
    obtain ⟨_,_,d,m⟩ := l
    exact (c _).mpr (.inl ((x _).mpr (.inr ((sub _ _ _ d).1 _ m))))
  have ar {i j e} (l : Leg_d D i j e) : M.mem e C := by
    obtain ⟨_,_,_,d,t,h,m⟩ := l
    exact (c _).mpr (.inr (rd_entry_bound_l a b
      (show Rd_entry_d i e U from ⟨t,h,(sub _ _ _ d).2 _ m⟩)).2)
  have cw : M.MemberSubset C W := fun _ t => (w _).mpr (.inl ((r _).mpr (.inl t)))
  refine ⟨W,K,fun _ m => cw _ (lv _ m),fun _ _ l => cw _ (lb l),
    fun _ _ _ l => cw _ (ar l),?_,?_,pack⟩
  · exact fun i y z ih l h => (w _).mpr (.inl ((r _).mpr (.inr
      ((o z).mpr ⟨i,lv _ ih,y,lb l,h⟩))))
  rintro i j e z ih jh l ⟨t,h,g⟩
  exact (w _).mpr (.inr ((q z).mpr ⟨i,lv _ ih,t,(o _).mpr ⟨j,lv _ jh,e,ar l,h⟩,g⟩))

end InfinitaryCombinatorics.Jensen.MorassTwo
