import Formalizations.CHBracket.FanGreedy
import Formalizations.CHBracket.ColorReading
import Formalizations.CHBracket.ColorBoxes
import Formalizations.CHBracket.FanLevels

/-!
# Finite requests for a common clopen test

There are two positions for each sign, each index in a possible list of
levels, and each old node. This number is fixed before the later height
is chosen.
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
open InfinitaryCombinatorics.CountableSupport.BinaryTree
namespace Fan
variable {w U T L E F G D H K I₀ p q r s t u v x y z n m l k i j a b : S.Domain}
local_alias "perf" => Perfect_d pairs w B T p
open Palette

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Jobs_d / jobs_m (A k B D) in S using I :=
  ⟪∃ X Y, Formula.satisfies_isCartesianProduct_iff(X,A,k) ∧
    Formula.satisfies_isCartesianProduct_iff(Y,B,B) ∧
    Formula.satisfies_isCartesianProduct_iff(D,X,Y)⟫

set_predicate Twin_d / twin_m (E s C) in S :=
  ⟪∃ x ∈ E, ∃ y ∈ E, s ⊆ x ∧ s ⊆ y ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(x,y) ∧
    x ∈ C ∧ y ∈ C⟫

set_predicate Miss_d / miss_m (E s C) in S :=
  ⟪∃ x ∈ E, ∃ y ∈ E, s ⊆ x ∧ s ⊆ y ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(x,y) ∧
    ¬ x ∈ C ∧ ¬ y ∈ C⟫

set_predicate Both_d / both_m (E s C) in S :=
  ⟪Twin_d(E,s,C) ∧ Miss_d(E,s,C)⟫

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Request_d / request_m (D R z) in S using I :=
  ⟪∃ s j a b E, box_sat_l(z,s,j,a,b) ∧ rd_entry0_sat_l(j,E,R) ∧ Heavy_d(E,s,D)⟫

set_predicate Offer_d / offer_m (R z t) in S :=
  ⟪∃ s j a b E, box_sat_l(z,s,j,a,b) ∧ rd_entry0_sat_l(j,E,R) ∧ t ∈ E ∧ s ⊆ t⟫

set_predicate Mark_d / mark_m (F a x) in S :=
  ⟪∃ z s j b, rd_entry0_sat_l(z,x,F) ∧ box_sat_l(z,s,j,a,b)⟫

include Z

theoremₛ jobs (A k B : S.Domain) : ∃ D, Jobs_d pairs A k B D := by
  obtain ⟨X,t⟩ := KP.kprod_exists_l kp A k
  obtain ⟨Y,u⟩ := KP.kprod_exists_l kp B B
  obtain ⟨D,h⟩ := KP.kprod_exists_l kp X Y
  exact ⟨D,X,Y,t,u,h⟩

theoremₛ jobs_finite (hw : S.IsOmega w) (f : Finite_d pairs w A) (g : S.mem k w)
    (t : Two_d S B) (d : Jobs_d pairs A k B D) : Finite_d pairs w D := by
  obtain ⟨_,_,x,y,h⟩ := d
  have l : Finite_d pairs w B :=
    ⟨B,two_nat Z hw t,ZF.exists_inclusionInjection zf pairs (fun _ h => h)⟩
  exact ZF.finite_product_l pairs zf hw (ZF.finite_product_l pairs zf hw f
    ⟨k,g,ZF.exists_inclusionInjection zf pairs (fun _ h => h)⟩ x)
    (ZF.finite_product_l pairs zf hw l l y) h

theoremₛ job (d : Jobs_d pairs A k B D) (u : S.mem s A) (v : S.mem j k)
    (h : S.mem a B) (l : S.mem b B) :
    ∃ z, S.mem z D ∧ Box_d (S := S) z s j a b := by
  obtain ⟨X,Y,x,y,f⟩ := d
  obtain ⟨p,g⟩ := (kp_pair_l kp).total s j
  obtain ⟨q,r⟩ := (kp_pair_l kp).total a b
  obtain ⟨z,m⟩ := (kp_pair_l kp).total p q
  exact ⟨z,(f z).mpr ⟨_,(x p).mpr ⟨_,u,_,v,g⟩,_,(y q).mpr ⟨_,h,_,l,r⟩,m⟩,
    box_of m g r⟩

end Fan
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
