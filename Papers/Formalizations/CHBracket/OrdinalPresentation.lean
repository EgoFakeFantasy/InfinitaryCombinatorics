import Formalizations.CHBracket.OrdinalCodes
import Formalizations.CHBracket.RelativeTables
import Formalizations.CHBracket.IterationZFC

/-!
# Two tables for the actual forcing

The first is its order on ordinal codes. The second records membership
in every proper initial segment. Both are subsets of κ × κ.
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

variable {κ X Y A B R Q : S.Domain}
variable {D V E F G H L i j p q r a b : S.Domain}

set_predicate Numbered_d / numbered_m (V F a b) in S :=
  ⟪∃ p q, entry_sat_l(p,a,F) ∧ entry_sat_l(q,b,F) ∧ entry_sat_l(p,q,V)⟫

set_predicate Earlier_d / earlier_m (G F i a) in S :=
  ⟪∃ C, entry_sat_l(i,C,G) ∧ ∃ p ∈ C, entry_sat_l(p,a,F)⟫

structure Presentation (I : kpair_convention_l.Interpretation S)
    (κ D V G B R L F : S.Domain) : Prop extends Numbering I κ D V B F where
  order : Table B B R (Numbered_d (S := S) V F)
  levels : Table κ B L (Earlier_d (S := S) G F)

include Z in
theoremₛ represent (f : Numbering pairs κ D V B F) (G : S.Domain) :
    ∃ R L, Presentation pairs κ D V G B R L F := by
  obtain ⟨T,t⟩ := KP.kprod_exists_l kp B B
  obtainₛ R, r := ⟪x ∈ T | ∃ a b, kpair_sat_l(x,a,b) ∧ numbered_sat_l(V,F,a,b)⟫
  obtain ⟨Q,q⟩ := KP.kprod_exists_l kp κ B
  obtainₛ L, l := ⟪x ∈ Q | ∃ i a, kpair_sat_l(x,i,a) ∧ earlier_sat_l(G,F,i,a)⟫
  exact ⟨R,L,f,cut_table kp t r,cut_table kp q l⟩

namespace Presentation
variable {z : S.Models ZFC}
    (C : Presentation (pairing z) κ D V G B R L F)
include C

theorem grids : GridSubset (S := S) κ R ∧ GridSubset (S := S) κ L := by
  constructor
  · intro x h
    obtain ⟨u,a,v,b,g⟩ := C.order.1 _ h
    exact ⟨_,C.sub _ a,_,C.sub _ b,g⟩
  intro x h
  obtain ⟨u,a,v,b,g⟩ := C.levels.1 _ h
  exact ⟨_,a,_,C.sub _ b,g⟩

theorem bounds (u : Entry_d S p a F) : S.mem p D ∧ S.mem a B :=
  ⟨(C.fn.2.1 p).mpr ⟨a,u⟩,C.fn.output_mem_of_pairMember u⟩

theorem read_order (o : Cond_order_d S D V D) (u : Entry_d S p a F) (v : Entry_d S q b F) :
    Entry_d S a b R ↔ Entry_d S p q V := by
  obtain ⟨hp,ha⟩ := C.bounds u
  obtain ⟨hq,hb⟩ := C.bounds v
  refine (C.order.2 _ _).trans ⟨?_,fun e => ⟨ha,hb,p,q,u,v,e⟩⟩
  rintro ⟨_,_,x,y,i,j,t⟩
  have hx := (C.bounds i).1
  have hy := (C.bounds j).1
  exact o.trans _ _ _ hp hx hq ((C.same u i).mp rfl).1
    (o.trans _ _ _ hx hy hq t ((C.same j v).mp rfl).1)

end Presentation

namespace Run
variable (P : Run S κ)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l P.z))

theorem initial (h : P.Row κ D V) (l : S.mem i κ) :
    ∃ X Y, P.Row i X Y := prefix_rows P.z P.it.1 h.1 l

theorem numbering (lt : Inaccessible_d I κ) (h : P.Row κ D V) :
    ∃ B F, Numbering I κ D V B F := by
  have z := ZFC.models_zf_l P.z
  obtain ⟨H,E,b,s,un,inc,_,cat⟩ := P.picked h (P.unrestricted lt h).1
  have inf : S.IsInfiniteCardinal I P.ω κ :=
    ⟨lt.2.1.1,ZF.exists_inclusionInjection z I (P.ordinal.transitive.memberSubset (P.omega_lt lt))⟩
  refine number P.z (P.stable h).1.order inc
    (ZFC.infinite_union_l I P.z P.hw inf b un ?_) ?_
  · intro A m
    obtain ⟨a,k,t⟩ := s A m
    exact le_comp z t (ZF.exists_inclusionInjection z I (P.ordinal.transitive.memberSubset k))
  intro p hp
  obtain ⟨i,X,ik,ix,px⟩ := P.early lt h hp
  obtain ⟨Y,iy⟩ := (P.it.1.relations.2.2 i).mp ((P.it.1.conditions.2.2 i).mpr ⟨X,ix⟩)
  have r : P.Row i X Y := ⟨ix,iy⟩
  have link := P.linked r h (P.ordinal.transitive.memberSubset ik)
  obtain ⟨q,m,t,u,v⟩ := cat _ _ _ ik r p px
  exact ⟨q,m,(link.order _ _ px t).mpr u,(link.order _ _ t px).mpr v⟩

theorem presentation (lt : Inaccessible_d I κ) (h : P.Row κ D V) :
    ∃ B R L F, Presentation I κ D V P.F B R L F := by
  obtain ⟨B,F,f⟩ := P.numbering lt h
  obtain ⟨R,L,c⟩ := represent P.z f P.F
  exact ⟨B,R,L,F,c⟩

end Run
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
