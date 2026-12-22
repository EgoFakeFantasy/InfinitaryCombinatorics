import Formalizations.UniversalNull.RegularOccurrence
import Formalizations.UniversalNull.Requirements
import YesMetaZFC.Model.Forcing.Boolean.NameComplete
import YesMetaZFC.Model.Forcing.Boolean.RegularGeneric

/-! The rectangles name a generic for the label order. This uses the
library's entire old power set in the assertion of genericity. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Insertion
variable {C O N u v d α β γ : M.Domain}
local_alias "down" => Below_d M C S C
local_alias "cmp" => Cmp_d M C S C
local_alias "properC" => Insertion.proper Z
variable (src : Cond_order_d M T R T) (hb : M.mem b T) (top : ∀ t, M.mem t T → ent t b R)
    (dst : Cond_order_d M C S C) (hc : M.mem c C) (high : ∀ x, M.mem x C → ent x c S)
    (reg : Regular_d M C S B V z) (alg : BooleanZF.Cba_d pairs B V z)
    (occ : Occurrences_d M T R C S H)

theoremₛ boolean_order (a : BooleanZF.Cba_d pairs B V z) : Cond_order_d M B V z :=
  ⟨a.order.refl,a.order.trans,fun p hp le => a.order.antisymm p z hp a.bot_mem le (a.bot_le p hp)⟩

include Z in
theoremₛ full_open (C S : M.Domain) : Ropen_d C S C C :=
  ⟨fun _ h => ⟨h,properC h⟩,fun _ _ _ h _ => h.1,fun _ h _ _ => h⟩

include Z dst reg in
theoremₛ generic_completion {Ω : M.Domain → Prop} (gen : Generic_d M C S C Ω) :
    Generic_d M B V z (fun Y => M.mem Y B ∧ ∃ x, Ω x ∧ M.mem x Y) := by
  obtain_dep ⟨x,gx⟩ := gen.inhabited
  apply ropen_local_generic_l zf dst (C := C) _ _ reg.2.1 (full_open Z C S) gen
  · exact ⟨x,gx,(gen.proper x gx).1⟩
  · exact fun X => (reg.1 X).trans ⟨fun op => ⟨op,fun p hp => (op.1 p hp).1⟩,And.left⟩
  exact fun U W hu hw => (reg.2.2 U W).trans ⟨fun h => h.2.2,fun h => ⟨hu,hw,h⟩⟩

include src hb top dst reg alg occ in
theoremₛ occurrence_generic {Ω : M.Domain → Prop} (gen : Generic_d M C S C Ω) :
    Generic_d M T R T (fun p => M.mem p T ∧ ∃ x, Ω x ∧ ent p x H) := by
  obtain_dep ⟨F,ff,read⟩ := occurrence_map Z dst reg T H
  have rm := occurrence_regular Z dst reg occ ff read
  have bC := (occurrence_top Z dst occ ff read src hb top C).mpr rfl
  obtain_dep ⟨x,gx⟩ := gen.inhabited
  have g := generic_completion Z dst reg gen
  have small := reg_generic_l src (boolean_order Z alg) zf rm g
    ⟨b,C,bC,ff.output_mem_of_pairMember bC,x,gx,(gen.proper x gx).1⟩
  have eq : Pull_generic_d M F (fun Y => M.mem Y B ∧ ∃ x, Ω x ∧ M.mem x Y) =
      (fun p => M.mem p T ∧ ∃ x, Ω x ∧ ent p x H) := by
    funext p
    apply propext
    rw [← pull_occurrence Z dst ff read gen p]
    exact ⟨fun ⟨Y,y,_,hit⟩ => ⟨Y,y,hit⟩,
      fun ⟨Y,y,hit⟩ => ⟨Y,y,ff.output_mem_of_pairMember y,hit⟩⟩
  exact eq ▸ small

include src hb top dst hc reg alg occ in
theoremₛ occurrence_name (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (dom : ∀ p x, ent p x H → M.mem p T) (_power : M.IsPowerSetOf W T)
    (name : Birth.RuleName_d M c T C H t) (nt : Name_d M C t) :
    Gn_d C S C c T R T W t c := by
  obtain_dep ⟨a,ca,na,_⟩ := zf_check_l M zf hc T
  obtain_dep ⟨r,cr,nr,_⟩ := zf_check_l M zf hc R
  obtain_dep ⟨l,cl,nl,_⟩ := zf_check_l M zf hc W
  refine ⟨nt,a,r,a,l,ca,cr,ca,cl,?_⟩
  apply forces_countable_l dst zf enum onto gn_body_m gn_body_closed_l _
    (Fin.cases nt (Fin.cases nl (Fin.cases na (Fin.cases nr (fun _ => na))))) hc (properC hc)
  intro Ω gen gc ξ vals
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l dst zf gen gc
  have active := Birth.active_of_domain Z dst gen gc e chk dom name (vals 0)
  have small := occurrence_generic Z src hb top dst reg alg occ gen
  have ext := extension_ext_l dst zf gen
  have law y : (extension_l M zf C S C Ω).mem y (ξ.bound 0) ↔
      ∃ p, (M.mem p T ∧ ∃ x, Ω x ∧ ent p x H) ∧ e p = y := by
    refine (active y).trans ⟨?_,?_⟩
    · rintro ⟨p,x,px,gx,eq⟩
      exact ⟨p,⟨dom p x px,x,gx,px⟩,eq⟩
    rintro ⟨p,⟨_,x,gx,px⟩,eq⟩
    exact ⟨p,x,px,gx,eq⟩
  have t4 : ξ.bound 4 = e T := qval_unique_l (vals 4) (chk T a ca)
  have t3 : ξ.bound 3 = e R := qval_unique_l (vals 3) (chk R r cr)
  have t2 : ξ.bound 2 = e T := qval_unique_l (vals 2) (chk T a ca)
  have t1 : ξ.bound 1 = e W := qval_unique_l (vals 1) (chk W l cl)
  apply (gset_sat_l ext ξ _ _ _ _ _).mpr
  change Gset_d (ξ.bound 4) (ξ.bound 3) (ξ.bound 2) (ξ.bound 1) (ξ.bound 0)
  rw [t4,t3,t2,t1]
  exact image_gset_l zf ext e inj all small law

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
