import Formalizations.CHBracket.HullOperations

/-!
# Skolem choices on pairs of parameters

A request asks for a witness in the chosen set whenever one exists
in the ambient carrier. A single application of internal choice covers
all parameter pairs for a fixed request.

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Measurables
open YesMetaZFC.SetTheory.LargeCardinal
open InfinitaryCombinatorics.CountableSupport (pairing)
open Alternating Alternating.Pool
variable {S : Structure.{1}} {κ U D J w A B R F E H T L K G Q N X Y V W P C O
  a b c d e f g h i j k l m n p q r s t u v x y z η μ χ δ ν α β γ : S.Domain}

set_predicate Answer_d / hullAnswer_m (X R p z) in S :=
  ⟪(∃ u ∈ X, rd_entry0_sat_l(p,u,R)) → rd_entry0_sat_l(p,z,R)⟫

def Request (X : S.Domain) (r : S.Domain → S.Domain → S.Domain → Prop) (N : S.Domain) : Prop :=
  ∀ x, S.mem x N → ∀ y, S.mem y N → (∃ z, S.mem z X ∧ r x y z) → ∃ z, S.mem z N ∧ r x y z

variable (M : Scale (S := S) κ)
local notation "I" => pairing M.zfc
local notation "size" => S.CardinalLessOrEqual I
local notation "short" => SmallSet_d I κ
variable {rel : S.Domain → S.Domain → S.Domain → Prop}
include M

theorem request (relation : ∃ R, ∀ p z, Rd_entry_d p z R ↔
    (∃ x, S.mem x X ∧ ∃ y, S.mem y X ∧ KPair_d S p x y) ∧ S.mem z X ∧
      ∃ x y, KPair_d S p x y ∧ rel x y z) :
    Enforce M X (Request X rel) := by
  obtain ⟨R,r⟩ := relation
  obtain ⟨P,t⟩ := KP.kprod_exists_l M.kp X X
  let ρ := ((⟨Fin.elim0,fun _ => X⟩ : Env S 0).push X).push R
  let φ : BinarySchema 2 := {code := closedₛ hullAnswer_m (.bound 3) (.bound 2) (.bound 1) .newest}
  have read p z : φ.denote ρ p z ↔ Answer_d (S := S) X R p z :=
    readₛ hullAnswer_sat_l M.zfc.1 ((ρ.push p).push z) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain ⟨F,f,e⟩ := ZFC.uniformize_formula_l I M.zfc φ ρ (X := P) (Y := X) (by
    intro p hp
    obtain ⟨x,m,_⟩ := (t _).mp hp
    by_cases h : ∃ u, S.mem u X ∧ Rd_entry_d p u R
    · obtain ⟨u,a,b⟩ := h
      exact ⟨u,a,(read _ _).mpr fun _ => b⟩
    exact ⟨x,m,(read _ _).mpr fun d => (h d).elim⟩)
  refine ⟨F,graph_budget M t f,?_⟩
  rintro N sub a x hx y hy ⟨z,m,h⟩
  obtain ⟨p,b⟩ := (pairing M.zfc).total x y
  have c := (t p).mpr ⟨x,sub _ hx,y,sub _ hy,b⟩
  obtain ⟨u,_,g⟩ := f.2.2 _ c
  have l := (read _ _).mp (e _ _ g)
    ⟨z,m,(r p z).mpr ⟨(t _).mp c,m,x,y,b,h⟩⟩
  obtain ⟨_,_,v,w,k,d⟩ := (r p u).mp l
  obtain ⟨rfl,rfl⟩ := kpair_injective_l S b k
  exact ⟨u,a _ hx _ hy _ ⟨p,b,g⟩,d⟩

theorem request_of_table (h : ∀ B, ∃ R, ∀ t, S.mem t R ↔ S.mem t B ∧
      ∃ p z, KPair_d S t p z ∧ ∃ x y, KPair_d S p x y ∧ rel x y z) :
    Enforce M X (Request X rel) := by
  obtain ⟨P,t⟩ := KP.kprod_exists_l M.kp X X
  obtain ⟨B,b⟩ := KP.kprod_exists_l M.kp P X
  obtain ⟨R,r⟩ := h B
  apply request M
  refine ⟨R,fun p z => ?_⟩
  exact ((cut_table M.kp (A := P) (B := X) (P := B) b r).2 p z).trans
    (and_congr (t _) Iff.rfl)

end Measurables
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
