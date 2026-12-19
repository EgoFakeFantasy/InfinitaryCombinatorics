import MorassRecordOrder

/-! # All earlier comparisons from the recorded rows

The map witnessing realization also witnesses the gap bound.
At the terminal height the same placements feed the existing
cofinal-thread construction.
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

namespace Ledger_d
variable (book : Ledger_d G B D S n)
include book

theoremₛ lifts :
    RealizesBelow_d G D n S ∧ ComparisonGaps_d G D n S := by
  constructor
  · intro i ih j jh ij f x y k a l b m xy ka lb
    obtain ⟨_,_,_,_,_,_,⟨_,_,_,_,pos,_,_,lift,_⟩,yb⟩ := book.lookup jh lb
    obtain ⟨g,mg,ab,read,_⟩ := lift _ ij _ _ _ _ _ _ m xy ka yb
    refine ⟨g,mg,ab,?_⟩
    intro t tx v u tv ku
    obtain ⟨w,vw,uw⟩ := read _ tx _ _ tv ku
    exact ⟨w,(pos _ _ _).mpr ⟨rfl,vw⟩,uw⟩
  rintro i ih j jh ij x y k a l b ⟨f,m,xy⟩ ka lb
  obtain ⟨_,_,_,_,_,_,⟨_,_,_,_,pos,_,_,lift,_⟩,yb⟩ := book.lookup jh lb
  obtain ⟨g,mg,ab,_,gaps⟩ := lift _ ij _ _ _ _ _ _ m xy ka yb
  refine ⟨g,mg,ab,?_⟩
  intro u ua v uv w wv
  rcases gaps _ ua _ uv _ wv with e|⟨t,ty,c,tc,d⟩
  · exact .inl e
  exact .inr ⟨t,ty,c,(pos _ _ _).mpr ⟨rfl,tc⟩,d⟩

theoremₛ stall : StallBelow_d G D n S := by
  intro j jn i ij g x y t z k a d l b m xy tx tz ka kd lb
  obtain ⟨_,_,_,_,_,_,⟨_,_,_,_,_,_,_,_,check,_⟩,yb⟩ := book.lookup jn lb
  exact check _ ij _ _ _ _ _ _ _ _ _ m xy tx tz ka kd yb

theoremₛ prepared (Z : M.Models ZF) (o : M.IsOrdinal n)
    (sub : M.MemberSubset n κ) (src : Sources_d κ B G) (branch : Branching_d G n) :
    Prepared_d G D n S :=
  ⟨book.addresses Z o,branch,book.lifts.1,fun _ m _ _ e => book.incoming sub src m e⟩

end Ledger_d

theoremₛ Built_d.complete (b : Built_d κ G B D S κ)
    (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (sys : ComparisonSystem_d κ θ B G) : Exists_d (pairs Z) κ θ := by
  obtain ⟨Q,read⟩ := threads_ex Z G D κ S θ
  have line : ThreadLine Z G D κ S θ Q :=
    ⟨b.stage Z,b.book.prepared Z b.1 (sub_id _) sys.1 sys.2.2.1,sys.2.2.2,read⟩
  obtain ⟨E,_,_,e⟩ := line.complete base ht b.2.2.1 b.2.2.2.1
  exact ⟨E,e⟩

end InfinitaryCombinatorics.Jensen.Morass
