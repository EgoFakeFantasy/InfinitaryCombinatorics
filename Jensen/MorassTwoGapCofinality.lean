import MorassTwoJointCut
import YesMetaZFC.SetTheory.Card.Cofinality.Comparison
import YesMetaZFC.SetTheory.Card.Cofinality.Existence

/-! # Cofinality of a permanent gap

The least bounds of the joint images form a nondecreasing cofinal
sequence of length the level index. Use the cofinality theorem for
such sequences inside the original model.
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

namespace PermanentGap_d
variable (gap : PermanentGap_d F ξ y) (st : Stage Z F N)
  (ξn : M.mem ξ N) (lim : M.IsLimitOrdinal ξ) (pt : Pt_d F ξ y)
include gap st ξn lim pt

omit gap in
theoremₛ above (uy : M.mem u y) :
    ∃ i, M.mem i ξ ∧ ∀ z, JointCut_d F i ξ y z → M.mem u z := by
  obtain ⟨_,t⟩ := lim.2.1
  obtain ⟨_,_,c,m⟩ := id pt
  obtain ⟨_,_,_,_,_,p,h,k⟩ := Ancestors_d.common st ξn lim t
    ⟨_,_,c,(st.row ξn c).1.transitive _ m _ uy⟩ pt
  exact ⟨_,p.1,fun _ cut => cut.2.1 _ uy ⟨_,_,_,p,h,k⟩⟩

theoremₛ limit : M.IsLimitOrdinal y := by
  obtain ⟨_,_,c,m⟩ := id pt
  obtain ⟨_,iξ⟩ := lim.2.1
  obtain ⟨_,v⟩ := gap.cut st ξn pt iξ
  refine ⟨(st.row ξn c).1.mem m,⟨_,v.1⟩,?_⟩
  intro _ uy
  obtain ⟨_,a,h⟩ := PermanentGap_d.above st ξn lim pt uy
  obtain ⟨_,b⟩ := gap.cut st ξn pt a
  exact ⟨_,b.1,h _ b⟩

theoremₛ cuts :
    ∃ f, M.IsCofinalNondecreasingOrdinalSequence (pairs Z) f ξ y ∧
      ∀ i z, Rd_entry_d i z f ↔ M.mem i ξ ∧ JointCut_d F i ξ y z := by
  let I := pairs Z
  have ly := gap.limit st ξn lim pt
  obtainₛ f, fn, read := ⟪i ∈ ξ ↦ z ∈ y | JointCut_d(F,i,ξ,y,z)⟫ using I
  case total => exact fun _ m => gap.cut st ξn pt m
  case unique =>
    intro i _ u v a b
    exact (a.le Z ly.1 b.1 b.2.1).antisymm Z (ly.1.mem b.1) (b.le Z ly.1 a.1 a.2.1)
  case bound => exact fun _ _ _ b => b.1
  have cut i z (e : Rd_entry_d i z f) := ((read _ _).mp e).2
  have seq : M.IsOrdinalValuedSequence I f ξ :=
    ⟨⟨lim.1,fn.1,fn.2.1⟩,fun i _ z e => ly.1.mem (cut i z e).1⟩
  obtainₛ R, ran := ⟪ranₛ(f)⟫ using I
  refine ⟨f,⟨ly,⟨seq,?_⟩,⟨ly.1,seq,R,ran,?_⟩,fun i _ z e => (cut i z e).1⟩,read⟩
  · intro i _ j jξ ij u v a b
    exact (cut i u a).mono (cut j v b) st ξn ly.1 ij jξ
  intro u
  constructor
  · intro uy
    obtain ⟨i,a,h⟩ := PermanentGap_d.above st ξn lim pt uy
    obtain ⟨z,b⟩ := gap.cut st ξn pt a
    exact ⟨z,(ran _).mpr ⟨i,(read _ _).mpr ⟨a,b⟩⟩,h _ b⟩
  rintro ⟨z,b,uz⟩
  obtain ⟨i,e⟩ := (ran _).mp b
  exact ly.1.transitive _ (cut i z e).1 _ uz

theoremₛ cofinality (cf : M.IsCofinality (pairs Z) κ ξ) :
    M.IsCofinality (pairs Z) κ y := by
  obtain ⟨_,seq,_⟩ := gap.cuts st ξn lim pt
  obtain ⟨_,c⟩ := ZF.cofinality_exists_l (pairs Z) Z seq.isLimitOrdinal
  exact (seq.cofinality_eq_lengthCofinality Z (pairs Z) cf c).symm ▸ c

end PermanentGap_d

end InfinitaryCombinatorics.Jensen.MorassTwo
