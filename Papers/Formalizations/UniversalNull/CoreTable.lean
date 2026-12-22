import Formalizations.UniversalNull.CoreRectangle

/-! The ground table records occurrence below a two-step condition.
All ground representatives are allowed. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open Mesh Birth
open Samples.Disintegration
open YesMetaZFC.SetTheory.Internal
open Forest Insertion Samples.Pricing
variable (ord : Cond_order_d M B R B) (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (alg : BooleanZF.Cba_d pairs D V z)
    (pr : Projection_d pairs C S B R f)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
    (base : Forest.Regular_d M B R K H z) (emb : Embedding_d pairs C f K H z D V F E)
variable {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω)
local_alias "Ext" => extension_l M zf B R B Ω
local_alias "ez" => preserves_zfc_l ord Z gen
local_alias "tar" => kpair_interpretation_l Ext (And.left ez) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
local_alias "hit" => Prefix.InFiber M Z B R Ω
variable {A' T' P' s' t' u' v' K' H' z' g' X' Y' G' r' Γ : (Ext).Domain}
    (va : Qval_d M B R B Ω A A') (vt : Qval_d M B R B Ω T T') (gb : Ω b)
    (oa : Cond_order_d Ext A' T' A') (ro : Forest.Regular_d Ext A' T' K' H' z')
    (ba : BooleanZF.Cba_d tar K' H' z')

variable (ι : M.Domain → (Ext).Domain) (inj : Function.Injective ι)
    (all : ∀ a y, (Ext).mem y (ι a) ↔ ∃ x, M.mem x a ∧ ι x = y)
    (read : ∀ x, (Ext).mem x Γ ↔ ∃ p, Ω p ∧ ι p = x)
    (chk : ∀ a u, Check_d M b a u → Qval_d M B R B Ω u (ι a))
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) (And.left ez)
local_alias "member" => image_member_l ι inj all

variable (hw : M.IsOmega w) (py : pow P w) (names : FactorNames_d M B R A T t)
    (book : ClosedBook_d M w P L) (vp : Qval_d M B R B Ω t P')
    (rand : Full_d pairs w P N O) (old : Forest.Regular_d M N O I J z)
    (ck : Check_d M b w k) (cl : Check_d M b L l)
    (cu : Check_d M b X u)

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate CoreTable_d / coreTable_m (w P N I B R b k t l C G) in M using K₀ :=
  ⟪∀ a x, entry_sat_l(a,x,G) ↔ a ∈ I ∧ x ∈ C ∧ ∃ p s X u, kpair_sat_l(x,p,s) ∧
    CantorMass.meas_sat_l(w,P,X) ∧ RandomInput.represents_sat_l(w,P,N,X,a) ∧
    check_sat_l(b,X,u) ∧ coreRect_sat_l(B,R,k,t,l,u,p,s)⟫

theoremₛ core_table (w P N I B R b k t l C : M.Domain) :
    ∃ G, CoreTable_d pairs w P N I B R b k t l C G := by
  obtainₛ U,un := ⟪I ∪ C⟫
  obtainₛ G,graph,rel := ⟪a,x ∈ U | a ∈ I ∧ x ∈ C ∧ ∃ p s X u, kpair_sat_l(x,p,s) ∧
    CantorMass.meas_sat_l(w,P,X) ∧ RandomInput.represents_sat_l(w,P,N,X,a) ∧
    check_sat_l(b,X,u) ∧ coreRect_sat_l(B,R,k,t,l,u,p,s)⟫ using pairs
  exact ⟨G,fun a x => (rel a x).trans ⟨fun h => h.2.2,fun h =>
    ⟨(un _).mpr (.inl h.1),(un _).mpr (.inr h.2.1),h⟩⟩⟩

variable (tab : CoreTable_d pairs w P N I B R b k t l C G)
    (ff : fn h I D)
    (map : ∀ a Y, ent a Y h ↔ M.mem a I ∧ EventClosure_d M C S G a Y)
    (random : Full_d tar (ι w) P' A' T') (nat : (Ext).IsOmega (ι w))

include ord step big gen va vt gb chk vp ck cl tab map in
theoremₛ core_hit (ay : ent a Y h) (mx : Meas_d pairs w P X) (xa : Represents_d pairs w P N X a)
    (core : Cores_d (Ext) (ι w) P' (ι L) (ι X) X')
    (rep : Represents_d tar (ι w) P' A' X' Y') (hs : (Ext).mem s' Y') : hit Y s' := by
  obtain ⟨ai,e⟩ := (map _ _).mp ay
  obtain ⟨sa,le⟩ := (rep _).mp hs
  obtain_dep ⟨x,p,s,xc,gp,xp,vs⟩ := (two_step_fiber_l ord zf gen step gb va s').mp sa
  obtain_dep ⟨u,cu,_,_⟩ := zf_check_l M zf step.base X
  obtain_dep ⟨y,q,yx,yq,gq,rect⟩ := core_rect_lift Z ord step big gen vt
    (chk _ _ ck) vp (chk _ _ cl) (chk _ _ cu) xc xp gp vs ⟨X',core,le⟩
  have occ := (tab _ _).mpr ⟨ai,yx.1,q,s,X,u,yq,mx,xa,cu,rect⟩
  exact ⟨y,q,s,occurrence_mem big e yx.1 occ,gq,yq,vs⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
