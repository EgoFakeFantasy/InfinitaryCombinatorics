import MorassVirtualCut

/-! # Reading the same earlier rows in a larger diagram

Only the target cell of an arrow is used to transport its graph.
All old placements therefore retain their comparison maps, gap
bounds and interval conditions.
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

def Copies (D E h : M.Domain) : Prop :=
  ∀ i, M.mem i h → ∀ u A, Cell_d E i u A ↔ Cell_d D i u A

namespace Copies
variable (old : Copies D E h)
include old

theoremₛ point (ih : M.mem i h) (a : Pt_d D i x) : Pt_d E i x := by
  obtain ⟨u,A,c,m⟩ := a
  exact ⟨u,A,(old i ih _ _).mpr c,m⟩

theoremₛ map (jh : M.mem j h) (a : Map_d D i j f) : Map_d E i j f := by
  obtain ⟨ij,u,A,c,m⟩ := a
  exact ⟨ij,u,A,(old j jh _ _).mpr c,m⟩

theoremₛ back (jh : M.mem j h) (a : Map_d E i j f) : Map_d D i j f := by
  obtain ⟨ij,u,A,c,m⟩ := a
  exact ⟨ij,u,A,(old j jh _ _).mp c,m⟩

theoremₛ addresses (b : Addresses_d D h S) : Addresses_d E h S := by
  refine ⟨?_,b.2⟩
  intro i x k a ih ka
  obtain ⟨kh,t,p⟩ := b.place ih ka
  exact ⟨kh,t,old.point kh p⟩

theoremₛ prepared (b : Prepared_d G D h S) : Prepared_d G E h S := by
  refine ⟨old.addresses b.1,b.2.1,?_,b.2.2.2⟩
  intro i ih j jh ij f x y k a l u m xy ka lu
  obtain ⟨g,d,r⟩ := b.2.2.1 _ ih _ jh ij _ _ _ _ _ _ _ m xy ka lu
  exact ⟨g,old.map (b.1.place jh lu).1 d,r⟩

theoremₛ gaps (b : Addresses_d D h S) (gap : ComparisonGaps_d G D h S) :
    ComparisonGaps_d G E h S := by
  intro i ih j jh ij x z k a l u e ka lu
  obtain ⟨f,d,r⟩ := gap _ ih _ jh ij _ _ _ _ _ _ e ka lu
  exact ⟨f,old.map (b.place jh lu).1 d,r⟩

theoremₛ stall (o : M.IsOrdinal h) (b : Addresses_d D h S) (filling : StallBelow_d G D h S) :
    StallBelow_d G E h S := by
  rintro j jh i ij g x y t z k a d l u m xy tx tz ka kd lu s sj ks no f v mf av ⟨r,mr,vu⟩
  exact filling _ jh _ ij _ _ _ _ _ _ _ _ _ _ m xy tx tz ka kd lu _ sj ks no _ _
    (old.back (o.transitive _ jh _ sj) mf) av ⟨r,old.back (b.place jh lu).1 mr,vu⟩

end Copies

theoremₛ Append_d.copies (a : Append_d D h E w A) : Copies D E h := a.1

theoremₛ Append_d.hit (a : Append_d D h E w A) (num : Numbered Z D h P T w)
    (read : ∀ k f, Rd_entry_d k f A ↔ Gate_d D h P T w k f)
    (e : Edge_d E s v h b) (qb : Rd_entry_d q b T) : Rd_entry_d s v q := by
  obtain ⟨f,⟨_,_,_,c,sf⟩,vb⟩ := e
  obtain ⟨rfl,rfl⟩ := (a.2 _ _).mp c
  obtain ⟨_,_,_,view⟩ := (read _ _).mp sf
  exact view.hit num vb qb

theoremₛ ThreadRanks.stall (ranks : ThreadRanks Z G D h S u Q P T w F)
    (law : NodeLaws_d G h) (old : StallBelow_d G D h S)
    (a : Append_d D h E w A)
    (read : ∀ k f, Rd_entry_d k f A ↔ Gate_d D h P T w k f) :
    StallInto_d G E h S h F := by
  intro i ih g x y t z k b d c m xy tx tz kb kd yc s sh ks no f v mf bv e
  obtain ⟨q,q₀,qc⟩ := ranks.rank.2 _ _ yc
  have yu := (ranks.rank.1.fn.bound_l yc).1
  have line := ranks.line
  exact line.prep.stall line.toStage law old (line.nodes.2.2 _ yu).1 q₀ ih m xy tx tz kb kd sh ks no
    (a.copies.back sh mf) bv (a.hit ranks.num read e qc)

end InfinitaryCombinatorics.Jensen.Morass
