import Formalizations.UniversalNull.RandomRect
import Formalizations.UniversalNull.FibreState
import YesMetaZFC.Model.Forcing.Proper.Generic.Evaluation
import YesMetaZFC.Model.Forcing.Ground.CheckPool

/-! Evaluation on the actual two-step fibre. The graph is a set in
the extension obtained from the library evaluation of the name pool. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open Guardrail.Prediction
open YesMetaZFC.SetTheory.Internal

open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
variable {Q M' E' I' J' L' U' V' W' Y' : M.Domain}

variable (M : Structure.{u}) in
set_predicate Survives_d / survives_m (C Γ X) in M :=
  ⟪∀ x, x ∈ X ↔ x ∈ C ∧ ∃ p ∈ Γ, ∃ s, kpair_sat_l(x,p,s)⟫

include Z in
theoremₛ fibre_graph (C A Γ G : M.Domain) :
    ∃ X F, Survives_d M C Γ X ∧ ∀ x y, ent x y F ↔ M.mem x X ∧ M.mem y A ∧
      ∃ p s, KPair_d M x p s ∧ ent s y G := by
  obtainₛ X,cut := ⟪x ∈ C | ∃ p ∈ Γ, ∃ s, kpair_sat_l(x,p,s)⟫
  obtainₛ J,un := ⟪X ∪ A⟫
  obtainₛ F,graph,law := ⟪x,y ∈ J | x ∈ X ∧ y ∈ A ∧ ∃ p s, kpair_sat_l(x,p,s) ∧ entry_sat_l(s,y,G)⟫ using pairs
  exact ⟨X,F,cut,fun x y => (law x y).trans ⟨fun h => h.2.2,
    fun h => ⟨(un x).mpr (.inl h.1),(un y).mpr (.inr h.2.1),h⟩⟩⟩

variable {Ω : M.Domain → Prop} (ord : Cond_order_d M B R B) (gen : Generic_d M B R B Ω)
local_alias "Ext" => extension_l M zf B R B Ω
variable (step : Two_step_d M B R B b A T W C S) (gb : Ω b)
    (ι : M.Domain → (Ext).Domain)
    (inj : Function.Injective ι)
    (all : ∀ a y, (Ext).mem y (ι a) ↔ ∃ x, M.mem x a ∧ ι x = y)
    {Γ : (Ext).Domain} (read : ∀ x, (Ext).mem x Γ ↔ ∃ p, Ω p ∧ ι p = x)
    {A' : (Ext).Domain} (va : Qval_d M B R B Ω A A')
local_alias "ez" => preserves_zfc_l ord Z gen
local_alias "mem'" => image_member_l ι inj all
include Z ord gen step gb inj all read va

theoremₛ evaluated_graph (chk : ∀ a u, Check_d M b a u → Qval_d M B R B Ω u (ι a)) :
    ∃ X F : (Ext).Domain, Survives_d Ext (ι C) Γ X ∧ ∀ x y, Entry_d Ext x y F ↔
      ∃ c p s, M.mem c C ∧ Ω p ∧ KPair_d M c p s ∧ ι c = x ∧ Qval_d M B R B Ω s y := by
  obtain_dep ⟨G,_,eval⟩ := ng_graph_l ord zf gen step.base
    (fun s hs => (show Name_d M B s from ⟨W,hs,step.closed⟩)) ι chk
  obtain_dep ⟨X,F,cut,law⟩ := fibre_graph ez (ι C) A' Γ G
  refine ⟨X,F,cut,?_⟩
  intro x y
  rw [law x y]
  constructor
  · rintro ⟨hx,_,p,s,key,sy⟩
    obtain_dep ⟨xc,r,gr,v,xr⟩ := (cut x).mp hx
    obtain_dep ⟨c,hc,rfl⟩ := (all C x).mp xc
    obtain_dep ⟨q,t,ct,rfl,rfl⟩ := image_kpair_pull_l kp ez.1 ι inj all key
    obtain ⟨eq,_⟩ := kpair_injective_l Ext key xr
    obtain_dep ⟨d,gd,ed⟩ := (read r).mp gr
    obtain_dep ⟨a,_,ea,ay⟩ := (eval (ι t) y).mp sy
    exact ⟨c,q,t,hc,inj (ed.trans eq.symm) ▸ gd,ct,rfl,inj ea ▸ ay⟩
  rintro ⟨c,p,s,hc,gp,key,rfl,sy⟩
  have pair := image_kpair_l ι all key
  have hy := (two_step_fiber_l ord zf gen step gb va y).mpr ⟨c,p,s,hc,gp,key,sy⟩
  exact ⟨(cut _).mpr ⟨(mem').mpr hc,ι p,(read _).mpr ⟨p,gp,rfl⟩,ι s,pair⟩,hy,ι p,ι s,pair,
    (eval _ _).mpr ⟨s,((two_step_mem_l step key).mp hc).1,rfl,sy⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
