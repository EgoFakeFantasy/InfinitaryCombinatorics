import Formalizations.CHBracket.QuotientMaps
import Formalizations.CHBracket.CutMarking

/-!
# The diagonal-root quotient is dense in the independent product

We use ground conditions whose restrictions lie in the generic.
The order on the synchronized pairs is the restriction of the
coordinatewise order. In particular compatibility is reflected.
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

abbrev Tail (G : S.Domain → Prop) (p) := Live L.X G p
abbrev Sync (G : S.Domain → Prop) (d) := Live L.Y G d

theorem tail_iff (h : T.first.Has p) (v : T.first.Cut κ p a) : L.Tail G p ↔ G a :=
  L.one.at_root ((L.single _ _).mpr ⟨h,v⟩)

theorem sync_iff (m : S.mem d C.D) (k : KPair_d S d r s) :
    L.Sync G d ↔ L.Tail G r := by
  obtain ⟨h,_,a,_,t,g⟩ := C.parts m k
  exact (L.two.at_root ((L.pair _ _ _ _ m k).mpr ⟨t,g⟩)).trans (L.tail_iff h t).symm

theorem components (m : L.Sync G d) (k : KPair_d S d r s) : L.Tail G r ∧ L.Tail G s := by
  have n := L.two.has m
  obtain ⟨h,l,a,_,e,f⟩ := C.parts n k
  have t := (L.sync_iff n k).mp m
  exact ⟨t,(L.tail_iff l.1 f).mpr ((L.tail_iff h e).mp t)⟩

include u

theorem synchronize (i : L.Tail G r) (j : L.Tail G s) :
    ∃ d x y, L.Sync G d ∧ KPair_d S d x y ∧ T.first.Le x r ∧ T.first.Le y s := by
  obtain ⟨a,k,v⟩ := i
  obtain ⟨b,l,w⟩ := j
  obtain ⟨g,z,ga,gb⟩ := u.directed _ _ v w
  obtain ⟨x,p,e⟩ := L.one.lift _ _ _ k (u.proper _ z).1 ga
  obtain ⟨y,q,t⟩ := L.one.lift _ _ _ l (u.proper _ z).1 gb
  obtain ⟨h,r'⟩ := (L.single _ _).mp p
  obtain ⟨n,s'⟩ := (L.single _ _).mp q
  obtain ⟨d,m,K⟩ := C.pair (r := x) (s := y) ⟨h,T.first.total n,g,r'.1.1,r',s'⟩
  exact ⟨d,x,y,(L.sync_iff m K).mpr ⟨g,p,z⟩,K,e,t⟩

theorem compatible (i : L.Sync G d) (j : L.Sync G e) (k : KPair_d S d p q)
    (l : KPair_d S e r s) :
    (∃ f, L.Sync G f ∧ C.source.Le f d ∧ C.source.Le f e) ↔
      (∃ x, L.Tail G x ∧ T.first.Le x p ∧ T.first.Le x r) ∧
      (∃ y, L.Tail G y ∧ T.first.Le y q ∧ T.first.Le y s) := by
  have h := L.two.has i
  have m := L.two.has j
  constructor
  · rintro ⟨f,z,v,w⟩
    have n := L.two.has z
    obtain ⟨x,y,t,_⟩ := (C.car _).mp n
    obtain ⟨a,b⟩ := L.components z t
    obtain ⟨xp,yq⟩ := (C.order n h t k).mp v
    obtain ⟨xr,ys⟩ := (C.order n m t l).mp w
    exact ⟨⟨x,a,xp,xr⟩,y,b,yq,ys⟩
  rintro ⟨⟨x,a,xp,xr⟩,y,b,yq,ys⟩
  obtain ⟨f,v,w,z,t,g,o⟩ := L.synchronize u a b
  have n := L.two.has z
  have z' := C.parts n t
  have i' := C.parts h k
  have j' := C.parts m l
  exact ⟨f,z,(C.order n h t k).mpr ⟨T.first.trans z'.1 (L.one.has a) i'.1 g xp,
    T.first.trans z'.2.1.1 (L.one.has b) i'.2.1.1 o yq⟩,
    (C.order n m t l).mpr ⟨T.first.trans z'.1 (L.one.has a) j'.1 g xr,
      T.first.trans z'.2.1.1 (L.one.has b) j'.2.1.1 o ys⟩⟩

end Roots
end Lifted.Tables
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
