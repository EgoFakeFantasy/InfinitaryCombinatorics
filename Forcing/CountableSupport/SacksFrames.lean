import SacksUnion
import BinaryFront

/-! The internal transition and answer tables for a Sacks fusion. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Sacks
open BinaryTree RowQuotient YesMetaZFC.SetTheory.Descriptive
variable {w A T B S p q r x y t s v u n a b i k m f g H D E J X Y L j z P F Q C W K V R G U : M.Domain}
local_alias "poset" => BinaryTree.Order pairs w B S A T false

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Moves_d / moves_m (w B U L) in M using I :=
  ⟪∀ m q n p, kpair_sat_l(U,m,q) → kpair_sat_l(L,n,p) →
    BinaryTree.raise_sat_l(w,B,p,n,m) ∧ BinaryTree.keeps_sat_l(m,p,q)⟫

/-- Q consists of pairs (height, tree) below R. V records the
fusion relation, J records answers dense below the tree. -/
structure Frames (I : kpair_convention_l.Interpretation M) (w B A T H R Q V J : M.Domain) : Prop where
  valid : ∀ L, M.mem L Q ↔ ∃ n p, M.mem n w ∧ M.mem p A ∧
    Entry_d M p R T ∧ KPair_d M L n p
  moves : ∀ U L, M.mem U Q → M.mem L Q → (Entry_d M U L V ↔ Moves_d I w B U L)
  answer : ∀ L n p, M.mem L Q → KPair_d M L n p → ∀ x,
    Entry_d M x L J ↔ M.mem x w ∧ DenseBit_d M A T H x p

theoremₛ frames (w B A T H R : M.Domain) : ∃ Q V J, Frames pairs w B A T H R Q V J := by
  obtainₛ E,cut := ⟪p ∈ A | entry_sat_l(p,R,T)⟫
  obtainₛ Q,prod := ⟪w × E⟫ using pairs
  obtainₛ V,graph,edge := ⟪U,L ∈ Q | moves_sat_l(w,B,U,L)⟫ using pairs
  obtainₛ W,un := ⟪w ∪ Q⟫
  obtainₛ J,tbl,law := ⟪x,L ∈ W | x ∈ w ∧ ∃ n p, kpair_sat_l(L,n,p) ∧ denseBit_sat_l(A,T,H,x,p)⟫
    using pairs
  refine ⟨Q,V,J,?_,?_,?_⟩
  · intro L
    constructor
    · intro hl
      obtain_dep ⟨n,hn,p,hp,pair⟩ := (prod L).mp hl
      obtain ⟨pa,pr⟩ := (cut p).mp hp
      exact ⟨n,p,hn,pa,pr,pair⟩
    rintro ⟨n,p,hn,hp,pr,pair⟩
    exact (prod L).mpr ⟨n,hn,p,(cut p).mpr ⟨hp,pr⟩,pair⟩
  · intro U L hu hl
    exact (edge U L).trans ⟨fun h => h.2.2,fun h => ⟨hu,hl,h⟩⟩
  intro L n p hl pair x
  constructor
  · intro h
    obtain_dep ⟨_,_,hx,m,q,other,dense⟩ := (law x L).mp h
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair other
    exact ⟨hx,dense⟩
  rintro ⟨hx,dense⟩
  exact (law x L).mpr ⟨(un x).mpr (.inl hx),(un L).mpr (.inr hl),hx,n,p,pair,dense⟩

theoremₛ inherit_bit (pos : poset) (data : Frames pairs w B A T H R Q V J)
    (hl : M.mem L Q) (hu : M.mem U Q) (ul : Entry_d M U L V)
    (mark : Entry_d M x L J) : Entry_d M x U J := by
  obtain_dep ⟨n,p,_,hp,_,np⟩ := (data.valid L).mp hl
  obtain_dep ⟨m,q,_,hq,_,mq⟩ := (data.valid U).mp hu
  have sub := (((data.moves U L hu hl).mp ul m q n p mq np).2).1
  obtain ⟨hx,hit⟩ := (data.answer L n p hl np x).mp mark
  refine (data.answer U m q hu mq x).mpr ⟨hx,fun r hr rq => ?_⟩
  exact hit r hr ((pos.edge r p).mpr ⟨hr,hp,Miller.go ((pos.edge r q).mp rq).2.2 sub⟩)

end Sacks
end InfinitaryCombinatorics.CountableSupport
