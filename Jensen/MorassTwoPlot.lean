import MorassTwoSpace

/-! # Reading three relations built by separation

`plot` joins three definable binary relations into one code. It is
parameterized by their graphs on the indicated square, never by an
external well-order or an assumed translation principle.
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


theoremₛ Le_d.inside (l : Le_d i j) (o : M.IsOrdinal H) (m : M.mem j H) : M.mem i H := by
  rcases l with rfl|p
  · exact m
  exact o.transitive _ m _ p

def Plot (W : M.Domain) (rel : M.Domain → M.Domain → Prop) : Prop :=
  ∃ G, Fine.Graph_d G ∧ ∀ i j, Rd_entry_d i j G ↔ M.mem i W ∧ M.mem j W ∧ rel i j

structure Picture (D H W m : M.Domain)
    (levels : M.Domain → M.Domain → Prop)
    (points : M.Domain → M.Domain → M.Domain → Prop)
    (images : M.Domain → M.Domain → M.Domain → M.Domain → Prop) : Prop where
  level : ∀ i j, M.mem i H → (Level_d m i j ↔ M.mem j W ∧ levels i j)
  point : ∀ i x y, M.mem i H → Label_d D i x → (Point_d m i x y ↔ M.mem y W ∧ points i x y)
  image : ∀ i j e t, M.mem j H → Leg_d D i j e →
    (Image_d m i j e t ↔ M.mem t W ∧ images i j e t)

theoremₛ Space.plot (bound : Space D H W K) (Z : M.Models ZF) (ord : M.IsOrdinal H)
    (levels : M.Domain → M.Domain → Prop)
    (points : M.Domain → M.Domain → M.Domain → Prop)
    (images : M.Domain → M.Domain → M.Domain → M.Domain → Prop)
    (lv : Plot W levels)
    (pt : Plot W fun z y => ∃ i x, KPair_d M z i x ∧ points i x y)
    (im : Plot W fun z t => ∃ i j e, Rd_triple_d z i j e ∧ images i j e t) :
    ∃ m, M.mem m K ∧ Picture D H W m levels points images := by
  let I := pairs Z
  obtain ⟨L,g,l⟩ := lv
  obtain ⟨P,h,p⟩ := pt
  obtain ⟨T,k,t⟩ := im
  obtain ⟨m,mk,c⟩ := bound.pack L P T
    ⟨g,fun _ _ e => ⟨((l _ _).mp e).1,((l _ _).mp e).2.1⟩⟩
    ⟨h,fun _ _ e => ⟨((p _ _).mp e).1,((p _ _).mp e).2.1⟩⟩
    ⟨k,fun _ _ e => ⟨((t _ _).mp e).1,((t _ _).mp e).2.1⟩⟩
  refine ⟨m,mk,?_,?_,?_⟩
  · exact fun i j ih => c.level.trans ((l i j).trans
      ⟨fun e => e.2,fun e => ⟨bound.level _ ih,e⟩⟩)
  · intro i x y ih a
    obtain ⟨z,b⟩ := I.total i x
    apply (c.point Z b).trans
    apply (p z y).trans
    refine ⟨?_,fun e => ⟨bound.pair _ _ _ ih a b,e.1,i,x,b,e.2⟩⟩
    rintro ⟨_,yw,_,_,b',e⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M b b'
    exact ⟨yw,e⟩
  intro i j e u jh a
  obtain ⟨w,w'⟩ := I.total j e
  obtain ⟨z,z'⟩ := I.total i w
  have b : Rd_triple_d z i j e := ⟨w,w',z'⟩
  apply (c.image Z b).trans
  apply (t z u).trans
  refine ⟨?_,fun r => ⟨bound.triple _ _ _ _ (ord.transitive _ jh _ a.1) jh a b,
    r.1,i,j,e,b,r.2⟩⟩
  rintro ⟨_,uw,_,_,_,b',r⟩
  obtain ⟨rfl,rfl,rfl⟩ := pc_triple_inj_l b b'
  exact ⟨uw,r⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
