import Formalizations.CHBracket.PackingTarget
import Formalizations.CHBracket.PoolPacking

/-!
# Returning the completed pattern through the root generic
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
variable {T : Lifted S κ w} (C : T.Tables)
variable {i j p q a b d e f r s x y : S.Domain}
open Transfer
variable {N E I D W A K H U V Z' : S.Domain}
namespace Pattern
variable {C : T.Tables} (t : C.Pattern b N E I D W)
    (c : T.Paint d) (sK : S.MemberSubset K d)
    (X : T.M₀.X.Domain)
    {g u z : S.Domain}
variable (L : C.Roots) {G : S.Domain → Prop} (gen : Generic_d S T.ground.B T.ground.R T.ground.B G)
    {π : Hom C.marking} (h : C.Colours π c H) (sum : C.source.Sum H K V)
    (gb : G b)
open Packing
variable {G₀ : S.Domain}
include t gen

theorem completed (graft : Grafts T.first N E I D A) (m : S.mem x N)
    (o : G u)
    (ok : Cert_d (S := S) T.κ₁ T.first.B T.first.R T.first.L κ c.first K N E I D W z u G₀) :
    ∃ q, L.Tail G q ∧ Rd_entry_d x q A ∧ Target T.first c.first κ K N I D W z q := by
  have top (i) (h : S.mem i C.J) : T.first.Valid i := ((C.scope _).mp h).2
  obtain ⟨Y,f,r⟩ := Packing.target T.first c.first κ K N I D W z
  have vl := Packing.values T.first f r t.cuts t.nodes top t.inc ok
  have ready := Packing.build T.hw t.fin graft vl t.cuts top x m
  obtain ⟨i,s,U,k,_,l,_⟩ := ok _ m
  have Z := T.W.zf
  let R := L.X
  let B := T.ground.B
  obtainₛ H, j := ⟪a ∈ B | ∃ q ∈ Y, rd_entry0_sat_l(x,q,A) ∧ rd_entry0_sat_l(q,a,R)⟫
  obtain ⟨a,v,e⟩ := gen.meets u o H (by
    intro p h
    have pg := (T.lower _).mp h.1
    obtain ⟨q,hq,b,d,g⟩ := l _ pg.1 pg ((T.lower_order h.1 (gen.proper _ o).1).mp h.2.2)
    obtain ⟨q',t',y,c'⟩ := ready i s U k q hq b d
    have qh := f.1 _ t'
    obtain ⟨b',m'⟩ := L.one.total qh
    have bh := (L.one.graph.bound_l m').2
    have bc := ((L.single _ _).mp m').2
    have bp := (T.lower_order bh h.1).mpr (bc.2.2 p pg.1 pg (T.first.trans qh b.1 pg.1 c' g))
    exact ⟨b',⟨bh,fun eq => KP.mem_irrefl_d T.W.kp _ (eq ▸ bh),bp⟩,
      (j _).mpr ⟨bh,q',t',y,m'⟩⟩)
  obtain ⟨_,q,i',m',k'⟩ := (j _).mp e
  exact ⟨q,⟨_,k',v⟩,m',((r q).mp i').2⟩

end Pattern
end Lifted.Tables
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}
open CountableModels CountableModels.SetForcing Constructible.Universe
variable {M : Structure.{1}}
open Cubical.Ramsey.Relative Cubical.Ramsey.Relative.Alternating
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

namespace Mixed
variable (A : Mixed M)
open Cuts YesMetaZFC.SetTheory.InnerModel

namespace Setup
variable {A : Mixed M} {d : M.Domain} {c : A.N.Domain} (t : A.Setup d c)
open Independent

namespace Product
variable {t : A.Setup d c} (P : t.Product)
variable {p q B U V H W : A.N.Domain} {r s x y z a b i j X Y : M.Domain}
open Axiomatization Palette Cuts.Reflection Cuts.Reading
variable {D : t.T.M₀.X.Domain} {Z J : A.N.Domain}
variable {K L : M.Domain}
variable {F G O Q R h a' b' : A.N.Domain}
open Lifted.Tables.Pattern Transfer
variable {N E I D₀ W₀ F₀ Y₀ g₀ u₀ : M.Domain}
variable {n r' i' f g U' V' H' : A.N.Domain}
open Packing

/-- A finite front with local gluing at each node. At its distinguished
node all permitted live completions preserve the requested grade. -/
def Front (Q R h p n : A.N.Domain) (N E I D₀ : M.Domain) :=
  ∃ T x, Grafts t.T.first N E I D₀ T ∧ M.mem x N ∧
    ∀ s, P.L.Tail t.G s → Rd_entry_d x s T →
      ∃ q, A.N.mem q Q ∧ Pool.Triple_d (S := A.N) R n q p ∧ Rd_entry_d q (A.e s) h

theorem packs_of_front (pat : t.C.Pattern b N E I D₀ W₀)
    (l : P.Front Q R h p n N E I D₀) : P.Packs Q R h p n N E I D₀ W₀ := by
  intro i Y u F _ _ a e
  obtain ⟨T,x,g,m,j⟩ := l
  obtain ⟨s,v,r,z⟩ := pat.completed t.table P.L t.gen g m a e
  obtain ⟨q,w,k,d⟩ := j _ v r
  exact ⟨q,w,k,s,v,d,z⟩

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
