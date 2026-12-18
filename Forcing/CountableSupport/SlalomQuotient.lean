import SlalomReading
import BoundLive

/-! Choose a single old slalom for all requested lengths in an actual quotient. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Narrow

variable {ω W D V b p q r s f g h i j x y n k H Y : M.Domain}
open Bounding (Table Mark_d)
variable {u v Y₀ h₀ h₁ u₀ v₀ W₀ A₀ : M.Domain}

open RowQuotient
variable {α β γ B R C S δ F K N X E L A τ a m y₀ : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U
local_alias "atRow" => Miller.CheckedAt Z Property ω Y₀ b

/-- The fixed alphabet and the small space used for the live predictors.
The table has been restricted to this alphabet before entering the iteration. -/
structure Predictors (I : kpair_convention_l.Interpretation M) (ω A₀ u₀ W Y₀ H : M.Domain) : Prop where
  family : Tests_d I ω Y₀
  pos : Positive_d I ω A₀
  width : Budget_d I ω u₀
  space : Space_d I ω A₀ u₀ W
  safe : Valid M A₀ H

theoremₛ predict (hw : M.IsOmega ω) (T : Table M ω D V H)
    (cap : Captured_d pairs ω Y₀) (test : Entry_d M A₀ W Y₀)
    (safe : ∀ q, M.mem q D → ∀ i x, Mark_d M H i x q → ∀ m, Entry_d M i m A₀ → M.mem x m)
    (hp : M.mem p D) :
    ∃ g, M.mem g W ∧ ∀ n, M.mem n ω → ∃ q, M.mem q D ∧ Entry_d M q p V ∧ Hit_d M H n q g := by
  obtain_dep ⟨f,fn,realize⟩ := Bounding.choose_answers Z hw T hp
  have lt : Bounding.Lt_d M f A₀ := by
    intro i x m ix im
    obtain_dep ⟨j,sj,hj⟩ := hw.1.2 i (fn.input_mem_of_pairMember ix)
    obtain_dep ⟨q,hq,_,hit⟩ := realize j hj
    exact safe q hq i x (hit i sj.predecessor_mem x ix) m im
  obtain_dep ⟨g,hg,sub⟩ := cap _ _ test f fn lt
  refine ⟨g,hg,fun n hn => ?_⟩
  obtain_dep ⟨q,hq,qp,hit⟩ := realize n hn
  refine ⟨q,hq,qp,fun i hi => ?_⟩
  obtain_dep ⟨x,_,ix⟩ := fn.2.2 i ((hw.isOrdinal kp).transitive n hn i hi)
  have mark := hit i hi x ix
  obtain_dep ⟨c,pair,hc⟩ := ix
  exact ⟨x,⟨c,pair,sub c hc⟩,mark⟩

section Images
variable {P : Structure.{u}} (z : P.Models ZFC) (e : M.Domain → P.Domain)
    (inj : Function.Injective e) (all : ∀ a y, P.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)

include Z z inj all in
theorem hit_iff : Hit_d P (e H) (e n) (e p) (e g) ↔ Hit_d M H n p g := by
  have edge := image_entry_iff_l e inj all (KP.exists_pair kp) z.1
  constructor
  · intro hit i hi
    obtain_dep ⟨v,iv,m⟩ := hit (e i) ((image_member_l e inj all).mpr hi)
    obtain_dep ⟨j,x,jx,ji,rfl⟩ := Bounding.mark_pull Z z e inj all m
    exact ⟨x,(edge i x g).mpr iv,inj ji ▸ jx⟩
  intro hit u hu
  obtain ⟨i,hi,rfl⟩ := (all n u).mp hu
  obtain_dep ⟨x,ix,m⟩ := hit i hi
  exact ⟨e x,(edge _ _ _).mp ix,Bounding.mark_image e all m⟩
end Images

theoremₛ predict_active (hw : M.IsOmega ω) (row : Row_stage_d M α B R b)
    (O : Cond_order_d M D V D) (link : Row_link_d pairs α B R D V)
    (gen : Generic_d M B R B U) (kept : atRow B R U)
    (pred : Predictors pairs ω A₀ u₀ W Y₀ H) (T : Table M ω D V H) (hp : Active M B D V U p) :
    ∃ g, M.mem g W ∧ ∀ n, M.mem n ω →
      ∃ q, Active M B D V U q ∧ Entry_d M q p V ∧ Hit_d M H n q g := by
  obtain_dep ⟨t,ut⟩ := gen.inhabited
  have ub := gen.upward t b ut row.base (row.top t (gen.proper t ut).1)
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l row.order zf gen ub
  have ez := preserves_zfc_l row.order Z gen
  have nat := image_omega_l (hEN := ez.1) e inj all zf
    (internal_foundation_l row.order zf gen) hw
    (fun Y => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l ez)) Y (e ω))
  obtain_dep ⟨Q,active,table⟩ := Bounding.quotient_table Z row O link gen e chk all inj T
  have cof := (checked_iff Z row.base ez e chk).mp kept
  have test := (pred.family A₀ W).mpr ⟨pred.pos,u₀,pred.width,pred.space⟩
  have edge := image_entry_iff_l e inj all (KP.exists_pair kp) ez.1
  obtain_dep ⟨u,hu,initial⟩ := predict ez nat table cof ((edge _ _ _).mp test) (by
    intro v hv i x hit m im
    obtain ⟨r,_,rfl⟩ := (active v).mp hv
    obtain_dep ⟨j,y,mark,rfl,rfl⟩ := Bounding.mark_pull Z ez e inj all hit
    obtain_dep ⟨l,d,ld,lj,rfl⟩ := image_entry_pull_l kp ez.1 e inj all im
    exact (image_member_l e inj all).mpr (pred.safe r j y mark d (inj lj ▸ ld)))
    ((active _).mpr ⟨p,hp,rfl⟩)
  obtain ⟨g,hg,rfl⟩ := (all W u).mp hu
  refine ⟨g,hg,fun n hn => ?_⟩
  obtain_dep ⟨v,hv,vp,hit⟩ := initial _ ((image_member_l e inj all).mpr hn)
  obtain ⟨q,hq,rfl⟩ := (active v).mp hv
  exact ⟨q,hq,(image_entry_iff_l e inj all (KP.exists_pair kp) ez.1 _ _ _).mpr vp,
    (hit_iff Z ez e inj all).mp hit⟩

end Narrow

end InfinitaryCombinatorics.CountableSupport
