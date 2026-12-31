import Formalizations.CHBracket.QuotientRectangle
import Formalizations.CHBracket.ColorFamily

/-!
# The partition after quotienting

The test for each piece is a regular open predicate on independent
pairs. The pieces are disjoint and have dense union. A subjoin is
equivalently a dense union of the corresponding quotient pieces.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Cuts
variable {w κ : S.Domain}

namespace Lifted.Tables
variable {T : Lifted S κ w} {C : T.Tables}
variable {i j p q a b d e f r s x y : S.Domain}
variable {X Y U V W G' : S.Domain} {G : S.Domain → Prop}

namespace Roots
variable (L : C.Roots) (u : Generic_d S T.ground.B T.ground.R T.ground.B G)
variable {K H A B n : S.Domain}
open Palette

def Piece (G : S.Domain → Prop) (H a r s : S.Domain) :=
  ∃ V, Rd_entry_d a V H ∧ L.Below G r s V

variable (t : C.source.Partition d H)
include u t

theorem same_piece (i : L.Tail G r) (j : L.Tail G s)
    (v : L.Piece G H a r s) (v' : L.Piece G H b r s) : a = b := by
  obtain ⟨V,k,h⟩ := v
  obtain ⟨W,l,g⟩ := v'
  obtain ⟨_,_,x,y⟩ := L.meet u i j (t.values _ _ k).2 h g
  exact t.disjoint _ _ _ _ _ k l x y

theorem pieces (i : L.Tail G r) (j : L.Tail G s) :
    ∃ x y, L.Tail G x ∧ L.Tail G y ∧ T.first.Le x r ∧ T.first.Le y s ∧
      ∃ a, S.mem a d ∧ L.Piece G H a x y := by
  obtain ⟨e,p,q,m,k,l,h⟩ := L.synchronize u i j
  have Z := T.W.zf
  let D := C.D
  obtainₛ X, v := ⟪z ∈ D | ∃ a V, rd_entry0_sat_l(a,V,H) ∧ z ∈ V⟫
  obtain ⟨f,g,b,n⟩ := L.two.survives T.W.zfc u (X := X) m (by
    intro x x' _
    obtain ⟨y,j,e,w⟩ := t.dense _ x'
    exact ⟨y,j,e,(v _).mpr ⟨j,w⟩⟩)
  obtain ⟨z,a,V,w,c⟩ := (v _).mp n
  obtain ⟨x,y,o,s'⟩ := (C.car _).mp z
  obtain ⟨w',e'⟩ := L.components g o
  obtain ⟨xp,yq⟩ := (C.order z (L.two.has m) o k).mp b
  have t' := C.parts (L.two.has m) k
  exact ⟨x,y,w',e',T.first.trans s'.1 t'.1 (L.one.has i) xp l,
    T.first.trans s'.2.1.1 t'.2.1.1 (L.one.has j) yq h,a,(t.values _ _ w).1,
    V,w,L.inside g o (t.values _ _ w).2 c⟩

theorem subjoin (s' : C.source.Sum H K U)
    (i : L.Tail G r) (j : L.Tail G s) :
    L.Below G r s U ↔
      ∀ p q, L.Tail G p → L.Tail G q → T.first.Le p r → T.first.Le q s →
        ∃ x y, L.Tail G x ∧ L.Tail G y ∧ T.first.Le x p ∧ T.first.Le y q ∧
          ∃ a, S.mem a K ∧ L.Piece G H a x y := by
  constructor
  · intro h p q a b l e
    obtain ⟨f,x,y,g,k,v,w,m⟩ := (L.direct u i j).mp h _ _ a b l e
    have Z := T.W.zf
    let D := C.D
    obtainₛ X, t' := ⟪z ∈ D | ∃ a ∈ K, ∃ V, rd_entry0_sat_l(a,V,H) ∧ z ∈ V⟫
    obtain ⟨z,n,r',b'⟩ := L.two.survives T.W.zfc u (X := X) g (by
      intro q hq j
      obtain ⟨x,f,l,m'⟩ := ((s' _).mp m).2 _ hq j
      exact ⟨x,f,l,(t' _).mpr ⟨f,m'⟩⟩)
    obtain ⟨z',a',s,V,r'',k'⟩ := (t' _).mp b'
    obtain ⟨c,d,k'',p'⟩ := (C.car _).mp z'
    obtain ⟨c',d'⟩ := L.components n k''
    obtain ⟨cx,dy⟩ := (C.order z' (L.two.has g) k'' k).mp r'
    have q' := C.parts (L.two.has g) k
    exact ⟨c,d,c',d',T.first.trans p'.1 q'.1 (L.one.has a) cx v,
      T.first.trans p'.2.1.1 q'.2.1.1 (L.one.has b) dy w,a',s,
      V,r'',L.inside n k'' (t.values _ _ r'').2 k'⟩
  intro h
  refine L.regular u i j (fun p q a b l e => ?_)
  obtain ⟨x,y,m,n,v,w,a,k,V,g,o'⟩ := h p q a b l e
  refine ⟨x,y,m,n,v,w,?_⟩
  intro f r s z j' h' x'
  obtain ⟨d,t',c,r'⟩ := o' f r s z j' h' x'
  have W := (t.values _ _ g).2
  exact ⟨d,t',c,(s' _).mpr ⟨W.1 _ r',fun q i l =>
    ⟨q,i,C.source.refl i,a,k,V,g,W.2.1 _ r' _ i l⟩⟩⟩

end Roots
end Lifted.Tables
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
