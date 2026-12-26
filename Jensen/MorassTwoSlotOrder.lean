import MorassTwoCopyPoints
import FineColex
import MorassSmall

/-! # Enumerating a copied row in lexicographic order

The generating pairs fit in a product of two small ordinals. The
well-order and its enumeration are internal to the given model of ZF.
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

namespace SlotLt_d

theoremₛ irr (Z : M.Models ZF) (c y : M.Domain) : ¬ SlotLt_d c y c y := by
  rintro (h|⟨_,h⟩)
  · exact KP.mem_irrefl_d (ZF.modelsKP Z) c h
  exact KP.mem_irrefl_d (ZF.modelsKP Z) y h

theoremₛ trans (p : SlotLt_d c x d y) (q : SlotLt_d d y e z)
    (oe : M.IsOrdinal e) (oz : M.IsOrdinal z) : SlotLt_d c x e z := by
  rcases p with p|⟨rfl,p⟩ <;> rcases q with q|⟨rfl,q⟩
  · exact .inl (oe.transitive _ q _ p)
  · exact .inl p
  · exact .inl q
  exact .inr ⟨rfl,oz.transitive _ q _ p⟩

theoremₛ compare (Z : M.Models ZF) (oc : M.IsOrdinal c) (od : M.IsOrdinal d)
    (ox : M.IsOrdinal x) (oy : M.IsOrdinal y) :
    (c = d ∧ x = y) ∨ SlotLt_d c x d y ∨ SlotLt_d d y c x := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oc od with rfl|a|b
  · rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ox oy with rfl|a|b
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr (.inl (.inr ⟨rfl,a⟩))
    exact .inr (.inr (.inr ⟨rfl,b⟩))
  · exact .inr (.inl (.inl a))
  exact .inr (.inr (.inl b))

end SlotLt_d

set_predicate BeforePair_d / morassTwoBeforePair_m (p q) in M :=
  ⟪∃ c y d z, kpair_sat_l(p,c,y) ∧ kpair_sat_l(q,d,z) ∧ SlotLt_d(c,y,d,z)⟫

theoremₛ BeforePair_d.read (p : KPair_d M x c y) (q : KPair_d M t d z) :
    BeforePair_d x t ↔ SlotLt_d c y d z := by
  refine ⟨?_,fun h => ⟨_,_,_,_,p,q,h⟩⟩
  rintro ⟨_,_,_,_,a,b,l⟩
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M a p
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M b q
  exact l

theoremₛ slot_order (Z : M.Models ZF) (ow : M.IsOrdinal w) (ov : M.IsOrdinal V)
    (cart : M.IsCartesianProduct (pairs Z) X w V) (sub : M.MemberSubset P X) :
    ∃ W, Fine.Order W P ∧
      ∀ p q, Rd_entry_d p q W ↔ M.mem p P ∧ M.mem q P ∧ BeforePair_d p q := by
  let I := pairs Z
  obtainₛ W, _rel, read := ⟪p, q ∈ P | BeforePair_d(p,q)⟫ using I
  refine ⟨W,?_,read⟩
  have coords p (hp : M.mem p P) := (cart p).mp (sub p hp)
  constructor
  · intro p hp h
    obtain ⟨c,_,y,_,a⟩ := coords p hp
    exact SlotLt_d.irr Z c y ((BeforePair_d.read a a).mp ((read p p).mp h).2.2)
  · intro p q r hp hq hr x y
    obtain ⟨_,_,_,_,a⟩ := coords p hp
    obtain ⟨_,_,_,_,b⟩ := coords q hq
    obtain ⟨_,ew,_,zv,d⟩ := coords r hr
    have h := (BeforePair_d.read a b).mp ((read _ _).mp x).2.2
    have k := (BeforePair_d.read b d).mp ((read _ _).mp y).2.2
    exact (read _ _).mpr ⟨hp,hr,(BeforePair_d.read a d).mpr (h.trans k (ow.mem ew) (ov.mem zv))⟩
  · intro p q hp hq
    obtain ⟨_,cw,_,yv,a⟩ := coords p hp
    obtain ⟨_,dw,_,zv,b⟩ := coords q hq
    rcases SlotLt_d.compare Z (ow.mem cw) (ow.mem dw) (ov.mem yv) (ov.mem zv) with ⟨rfl,rfl⟩|l|l
    · exact .inl (kpair_unique_l M Z.1 a b)
    · exact .inr (.inl ((read _ _).mpr ⟨hp,hq,(BeforePair_d.read a b).mpr l⟩))
    exact .inr (.inr ((read _ _).mpr ⟨hq,hp,(BeforePair_d.read b a).mpr l⟩))
  intro T tp ne
  obtainₛ C, pick := ⟪c ∈ w | ∃ p ∈ T, ∃ y, kpair_sat_l(p,c,y)⟫
  obtain ⟨p,pt⟩ := ne
  obtain ⟨_,cw,y,_,a⟩ := coords p (tp _ pt)
  obtain ⟨c,cc,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨_,(pick _).mpr ⟨cw,p,pt,y,a⟩⟩
  obtain ⟨cw',q,qt,z,b⟩ := (pick c).mp cc
  obtain ⟨_,_,_,zv,e⟩ := coords q (tp _ qt)
  have zv' : M.mem z V := (kpair_injective_l M e b).2 ▸ zv
  obtainₛ B, row := ⟪y ∈ V | ∃ p ∈ T, kpair_sat_l(p,c,y)⟫
  obtain ⟨x,xb,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨_,(row _).mpr ⟨zv',q,qt,b⟩⟩
  obtain ⟨xv,u,ut,ux⟩ := (row x).mp xb
  refine ⟨u,ut,?_⟩
  intro v vt
  obtain ⟨d,dw,l,lv,h⟩ := coords v (tp _ vt)
  have mk (r : SlotLt_d c x d l) : Rd_entry_d u v W :=
    (read _ _).mpr ⟨tp _ ut,tp _ vt,(BeforePair_d.read ux h).mpr r⟩
  rcases ow.compare_eq_l Z.1 cw' dw with rfl|lt|lt
  · rcases ov.compare_eq_l Z.1 xv lv with rfl|lt|lt
    · exact .inl (kpair_unique_l M Z.1 ux h)
    · exact .inr (mk (.inr ⟨rfl,lt⟩))
    exact (least _ ((row _).mpr ⟨lv,v,vt,h⟩) lt).elim
  · exact .inr (mk (.inl lt))
  exact (min _ ((pick _).mpr ⟨dw,v,vt,l,h⟩) lt).elim

end InfinitaryCombinatorics.Jensen.MorassTwo
