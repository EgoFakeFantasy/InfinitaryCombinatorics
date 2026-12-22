import Formalizations.UniversalNull.RejectedSlots
import Formalizations.UniversalNull.FixedRejection

/-! A gap in the target event has a refinement on a rejected input cylinder. The prefix decision and the input are selected in the same generic. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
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
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Forest Insertion
open RandomInput Prefix Support
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (ord : Cond_order_d M B R B) (top : ∀ p, M.mem p B → ent p b R)
    (names : FactorNames_d M B R A T t) (pool : Name_pool_d M B A t W)
    (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (alg : BooleanZF.Cba_d pairs D V z)
variable {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω)
local_alias "Ext" => extension_l M zf B R B Ω
local_alias "ez" => preserves_zfc_l ord Z gen
local_alias "hit" => Prefix.InFiber M Z B R Ω
variable {A' T' P' s' t' u' v' Γ : (Ext).Domain}
    (va : Qval_d M B R B Ω A A') (vt : Qval_d M B R B Ω T T')
    (vp : Qval_d M B R B Ω t P') (gb : Ω b)
variable (ι : M.Domain → (Ext).Domain)
    (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
    (inj : Function.Injective ι)
    (all : ∀ q v, (Ext).mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "mem'" => image_member_l ι inj all

variable {Φ Ψ Λ Z₀ Z₁ z₀ : M.Domain}
    (ck : Check_d M b w k) (hy : M.mem Y D)
local_alias "rejects" => fun u p => ¬ HasMajority_d M B R b w Y u p
local_alias "sl" => fun u x => Slot_d M B R b A t k u C x
local_alias "rand" => Full_d (pairing ez) (ι w) P' A' T'
local_alias "ex" => fun u v => Expand_d (Ext) (ι w) P' (ι u) v
local_alias "bad" => fun u x => RejectedStep_d M w P B R b A t k C S Y u x

include ord step big reg gen va vt gb hy chk in
theoremₛ see_rejection (random : rand) (hx : M.mem x C) (xp : KPair_d M x p s)
    (gp : Ω p) (vs : Qval_d M B R B Ω s s') (no : AvoidsEvent_d M S Y x)
    (exp : ex I u') (dom : DominatesBox_d (pairing ez) (ι w) P' u' s') :
    ∃ r, Ω r ∧ rejects I r := by
  obtainₛ H,test := ⟪q ∈ B | majorityWitness_sat_l(B,R,b,w,Y,I,q) ∨
    ¬ hasMajority_sat_l(B,R,b,w,Y,I,q)⟫
  obtain_dep ⟨q,gq,qh⟩ := gen.meets p gp H (by
    intro r hr
    by_cases h : HasMajority_d M B R b w Y I r
    · obtain ⟨a,ha,ar,yes⟩ := h
      exact ⟨a,⟨ha,Insertion.proper Z ha,ar⟩,(test _).mpr ⟨ha,.inl yes⟩⟩
    exact ⟨r,below_refl_l ord hr.1 hr.2.1,(test _).mpr ⟨hr.1,.inr h⟩⟩)
  rcases ((test _).mp qh).2 with wit|miss
  · obtain_dep ⟨v,hv,maj⟩ := (witness_in_fiber Z ord step reg gen hy ι chk).mp ⟨q,gq,wit⟩
    have apart := no_fiber_overlap Z ord step big reg gen va vt hy hx xp gp vs no hv
    have hs := (two_step_fiber_l ord zf gen step gb va s').mpr ⟨x,p,s,hx,gp,xp,vs⟩
    have ha := fiber_member Z ord step reg gen va gb hy hv
    have nz : (Ext).Models ZFC := ez
    obtainₛ L,cut := ⟪y ∈ v | y ∈ s'⟫
    have nul := apart_null ez random hs ha apart (X := L) (fun z => (cut z).trans and_comm)
    exact (maj P' u' random.2.1.1 exp (dom.2 v ⟨L,cut,nul⟩)).elim
  exact ⟨q,gq,miss⟩

include hw py enum onto ord top names pool step big reg gen va vt vp gb hy chk inj all ck in
theoremₛ reject_gap (random : rand) (hx : M.mem x C) (xp : KPair_d M x p s)
    (gp : Ω p) (vs : Qval_d M B R B Ω s s') (no : AvoidsEvent_d M S Y x)
    (cu : Clopen_d M w P U) (inside : ∀ y, (Ext).mem y s' → InTree_d (Ext) (ι w) (ι U) y) :
    ∃ y, Below_d M C S C y x ∧ bad U y := by
  have hs := (two_step_fiber_l ord zf gen step gb va s').mpr ⟨x,p,s,hx,gp,xp,vs⟩
  obtain_dep ⟨I,box,iu,U',exp,maj⟩ := dominant_cell Z hw py ez ι inj all random hs cu inside
  obtain_dep ⟨q,gq,nq⟩ := see_rejection Z ord step big reg gen va vt gb ι chk hy
    random hx xp gp vs no exp maj
  obtain_dep ⟨a,slot⟩ := full_slot Z hw py ord names pool step enum onto (box_clopen box) ck
    (positive_box box)
  obtain_dep ⟨u,V',au,vu,hv,e⟩ := slot_value Z ord top names step gen va vp gb ι chk inj all ck slot
  have eq := (preserves_zfc_l ord Z gen).1.eq_of_same_members V' U'
    (fun y => (e y).trans (exp y).symm)
  subst V'
  obtain_dep ⟨v,vx,vy⟩ := box_overlap ez random hs hv maj
  obtain_dep ⟨d,m,l,dm,gm,_,dx,da⟩ := two_step_common_l ord zf gen step big va vt hx slot.1
    xp au gp gb vs vu vx.1 vx.2.2 vy
  obtain_dep ⟨n,gn,nm,nq'⟩ := gen.directed _ _ gm gq
  have ne := gen.proper _ gn
  obtain_dep ⟨j,jn,jd⟩ := two_step_lift_l ord zf step big (qval_name_l vt) dx.1 dm ⟨ne.1,ne.2,nm⟩
  exact ⟨j,below_trans_l big hx jd dx,n,l,jn,I,box,iu,
    rejection_down ord (gen.proper _ gq).1 ne.1 nq' nq,a,slot,(below_trans_l big slot.1 jd da).2.2⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
