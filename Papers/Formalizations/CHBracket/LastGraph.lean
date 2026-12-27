import Formalizations.CHBracket.LastDensity

/-!
# The pullback of the permitted colors and the generic selection lemma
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

variable {κ X Y A B R C Q : S.Domain}
namespace Last
open Object
variable {F H U V D W L c d a b w p q x y : S.Domain}

set_predicate Safe_d / safe_m (X B R Y W) in S :=
  ⟪∀ i ∈ X, ∀ j ∈ X, ¬ Formula.satisfies_extensionalEq_iff_eq(i,j) →
    ∀ p ∈ B, ∀ q ∈ B, rd_entry0_sat_l(i,p,Y) → rd_entry0_sat_l(j,q,Y) →
    ∀ r ∈ B, rd_entry0_sat_l(r,p,R) → rd_entry0_sat_l(r,q,R) → rd_entry0_sat_l(i,j,W)⟫

set_predicate Good_d / good_m (X B R W) in S :=
  ⟪∃ Y, Frequent_d(X,B,R,Y) ∧ Safe_d(X,B,R,Y,W)⟫

def Allowed (I : kpair_convention_l.Interpretation S) (F c a b i j : S.Domain) :=
  ∃ x y, Rd_entry_d i x F ∧ Rd_entry_d j y F ∧
    (Edge_d I c x y a ∨ Edge_d I c x y b)

include Z in
theoremₛ graph (X F c a b : S.Domain) :
    ∃ W, Table X X W (Allowed pairs F c a b) := by
  obtain ⟨C,l⟩ := KP.kprod_exists_l kp X X
  obtainₛ W, h := ⟪u ∈ C | ∃ i j, kpair0_sat_l(u,i,j) ∧
    ∃ x y, rd_entry0_sat_l(i,x,F) ∧ rd_entry0_sat_l(j,y,F) ∧
    (edge_sat_l(c,x,y,a) ∨ edge_sat_l(c,x,y,b))⟫ using pairs
  exact ⟨W,cut_table kp l h⟩

end Last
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
open Axiomatization Axiomatization.Inside
variable {X Y F γ i B R : M.Domain} {Z W : A.N.Domain}

theorem final_regular :
    A.N.IsRegularCardinal (pairing A.map.zfc) (A.e A.P.X) := by
  have z := ZFC.models_zf_l A.map.zfc
  let I := pairing A.map.zfc
  obtain ⟨f,b⟩ := ZF.exists_identityBijection z I (A.e A.P.ω)
  exact ZFC.hartogs_regular_l I A.map.zfc A.map.nat ⟨ZF.omega_cardinal_l I z A.map.nat,f,b.1⟩
    A.map.first


theorem early_table {Y : M.Domain} {E : A.N.Domain → A.N.Domain → Prop}
    (x : SmallSet_d (pairing A.P.z) A.length X)
    (y : SmallSet_d (pairing A.P.z) A.length Y)
    (h : Table (A.e X) (A.e Y) W E) : A.Early W := by
  obtain ⟨C,c⟩ := KP.kprod_exists_l A.ground_kp X Y
  apply A.capture (SmallSet_d.product A.P.z A.ready.2.1 x y c)
  intro p v
  obtain ⟨u,m,z,n,l⟩ := h.1 p v
  obtain ⟨r,b,rfl⟩ := (A.map.full _ _).mp m
  obtain ⟨s,d,rfl⟩ := (A.map.full _ _).mp n
  obtain ⟨q,k⟩ := (kp_pair_l A.ground_kp).total r s
  exact (A.map.full _ _).mpr ⟨_,(c _).mpr ⟨_,b,_,d,k⟩,
    kpair_unique_l _ A.map.zfc.1 (A.pair_iff.mp k) l⟩

open Last
variable {F c d a b : A.N.Domain}

def Link (F c a b W : A.N.Domain) :=
  Table (A.e A.P.X) (A.e A.P.X) W (Allowed (pairing A.map.zfc) F c a b)

theorem link_early (h : A.Link F c a b W) : A.Early W := by
  have e := SmallSet_d.ordinal A.P.z (A.P.first_lt A.ready.2.1)
  exact A.early_table e e h

theorem early_link (F c a b : A.N.Domain) : ∃ W, A.Link F c a b W ∧ A.Early W := by
  obtain ⟨W,m⟩ := graph A.map.zfc (A.e A.P.X) F c a b
  exact ⟨_,m,A.link_early m⟩

end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
