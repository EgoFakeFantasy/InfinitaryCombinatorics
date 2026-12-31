import Formalizations.CHBracket.QuotientComparison
import Formalizations.CHBracket.QuotientPair

/-!
# Testing a ground Boolean value in the product of two quotients

The relation is evaluated on independent pairs. Synchronized pairs
are used only as a dense suborder. It is regular with respect to the
full coordinatewise order on the surviving factors.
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

def Below (G : S.Domain → Prop) (r s U : S.Domain) :=
  ∀ d x y, L.Sync G d → KPair_d S d x y → T.first.Le x r → T.first.Le y s →
    ∃ e, L.Sync G e ∧ C.source.Le e d ∧ S.mem e U

theorem inside (z : L.Sync G d) (k : KPair_d S d r s)
    (o : C.source.Open U) (h : S.mem d U) : L.Below G r s U := by
  intro e x y m l a b
  have e' := L.two.has m
  exact ⟨e,m,C.source.refl e',o.2.1 d h e e' ((C.order e' (L.two.has z) l k).mpr ⟨a,b⟩)⟩

theorem lower (i : L.Tail G r) (j : L.Tail G s) (t : L.Below G r s U)
    (a : L.Tail G x) (b : L.Tail G y) (k : T.first.Le x r) (l : T.first.Le y s) :
    L.Below G x y U := by
  intro d p q m n v w
  have h := C.parts (L.two.has m) n
  exact t d p q m n (T.first.trans h.1 (L.one.has a) (L.one.has i) v k)
    (T.first.trans h.2.1.1 (L.one.has b) (L.one.has j) w l)

include u

theorem direct (i : L.Tail G r) (j : L.Tail G s) :
    L.Below G r s U ↔
      ∀ x y, L.Tail G x → L.Tail G y → T.first.Le x r → T.first.Le y s →
        ∃ d a b, L.Sync G d ∧ KPair_d S d a b ∧ T.first.Le a x ∧ T.first.Le b y ∧ S.mem d U := by
  constructor
  · intro t x y a b l m
    obtain ⟨d,p,q,k,n,v,w⟩ := L.synchronize u a b
    obtain ⟨e,g,h,s'⟩ := L.lower i j t a b l m d p q k n v w
    obtain ⟨r,s,z,_⟩ := (C.car _).mp (L.two.has g)
    obtain ⟨rp,sq⟩ := (C.order (L.two.has g) (L.two.has k) z n).mp h
    have j' := C.parts (L.two.has g) z
    have x' := C.parts (L.two.has k) n
    exact ⟨e,r,s,g,z,T.first.trans j'.1 x'.1 (L.one.has a) rp v,
      T.first.trans j'.2.1.1 x'.2.1.1 (L.one.has b) sq w,s'⟩
  intro t d x y g k v w
  obtain ⟨p,q⟩ := L.components g k
  obtain ⟨e,a,b,l,n,o,f,h⟩ := t x y p q v w
  exact ⟨e,l,(C.order (L.two.has l) (L.two.has g) n k).mpr ⟨o,f⟩,h⟩

theorem regular (i : L.Tail G r) (j : L.Tail G s)
    (h : ∀ x y, L.Tail G x → L.Tail G y → T.first.Le x r → T.first.Le y s →
      ∃ p q, L.Tail G p ∧ L.Tail G q ∧ T.first.Le p x ∧ T.first.Le q y ∧ L.Below G p q U) :
    L.Below G r s U := by
  apply (L.direct u i j).mpr
  intro x y a b e l
  obtain ⟨p,q,k,z,v,w,g⟩ := h x y a b e l
  obtain ⟨d,f,t,m,n,o,r',s'⟩ := (L.direct u k z).mp g p q k z
    (T.first.refl (L.one.has k)) (T.first.refl (L.one.has z))
  have t' := C.parts (L.two.has m) n
  exact ⟨d,f,t,m,n,T.first.trans t'.1 (L.one.has k) (L.one.has a) o v,
    T.first.trans t'.2.1.1 (L.one.has z) (L.one.has b) r' w,s'⟩

theorem meet (i : L.Tail G r) (j : L.Tail G s) (o : C.source.Open U)
    (t : L.Below G r s U) (v : L.Below G r s V) :
    ∃ d, L.Sync G d ∧ S.mem d U ∧ S.mem d V := by
  obtain ⟨d,x,y,g,k,l,m,h⟩ := (L.direct u i j).mp t _ _ i j
    (T.first.refl (L.one.has i)) (T.first.refl (L.one.has j))
  obtain ⟨e,a,b,c⟩ := v d x y g k l m
  exact ⟨e,a,o.2.1 _ h _ (L.two.has a) b,c⟩

end Roots
end Lifted.Tables
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
