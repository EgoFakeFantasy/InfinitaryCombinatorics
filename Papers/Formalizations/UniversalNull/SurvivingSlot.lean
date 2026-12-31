import Formalizations.UniversalNull.RejectedSlots
import Formalizations.UniversalNull.DominantCell

/-! In a prefix generic, a positive part of the input cylinder avoids the images of all rejected conditions. Density in the iteration would imply density in the full random fibre. -/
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

include Z in
theoremₛ expanded_subset (sub : M.MemberSubset I U)
    (a : Expand_d M w P I X) (b : Expand_d M w P U Y) :
    M.MemberSubset X Y := by
  intro x hx
  obtain ⟨xp,tr⟩ := (a _).mp hx
  refine (b _).mpr ⟨xp,?_⟩
  intro n hn
  obtain ⟨y,hy,xy⟩ := tr n hn
  exact ⟨y,sub _ hy,xy⟩

include hw py ord top names step big reg gen va vt vp gb chk inj all ck hy in
theoremₛ surviving_slot (random : rand) (hitY : hit Y s') (box : DyadicBox_d M w P U)
    (slot : sl U x) (tested : ex U u') (majority : ¬ AtMostHalf_d (pairing ez) (ι w) P' u' s') :
    ¬ Dense_d M C S C (fun y => bad U y) x := by
  intro dense
  have nat := (checked_law Z ez ι inj all hw py).1
  have power := random.2.1.1
  obtain_dep ⟨s,X',xs,vs,mx,actual⟩ := slot_value Z ord top names step gen va vp gb ι chk inj all ck slot
  have eq := (preserves_zfc_l ord Z gen).1.eq_of_same_members X' u'
    (fun y => (actual y).trans (tested y).symm)
  subst X'
  obtain_dep ⟨K',meas,pos,ku,gap⟩ := majority_core ez nat power
    (box_clopen (expand_box Z hw py ez ι inj all power box tested)) majority
  have hk := (random.1 _).mpr ⟨meas,pos⟩
  obtainₛ L,read := ⟪y ∈ C | rejectedStep_sat_l(w,P,B,R,b,A,t,k,C,S,Y,U,y)⟫
  have dl : Dense_d M C S C (fun y => M.mem y L) x := by
    intro y yx
    obtain ⟨r,ry,br⟩ := dense y yx
    exact ⟨r,ry,(read _).mpr ⟨ry.1,br⟩⟩
  obtain_dep ⟨F',image⟩ := two_step_image_l ord zf gen step L
  obtain_dep ⟨v,hv,vk,vf⟩ := two_step_image_dense_l ord zf gen step big va vt image slot.1 xs gb vs
    dl K' ⟨hk,(random.2.1.2.2.2.1 _ hk _ mx).mpr ku⟩
  obtain_dep ⟨y,q,r,hc,yl,gq,yq,vr⟩ := (image v).mp vf
  obtain_dep ⟨p,j,yp,I,cell,iu,no,d,sl',yd⟩ := ((read _).mp yl).2
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M yp yq
  obtain_dep ⟨V',iv,sub⟩ := slot_below Z ord top names step gen va vt vp gb ι chk inj all ck
    random sl' hc yp gq vr yd
  have sm := rejected_half Z ord step reg gen ι chk hy gq no hitY power iv
  have excl := gap V' (expand_box Z hw py ez ι inj all power cell iv)
    (expanded_subset ez ((subset_iff ι inj all).mpr iu) iv tested) sm
  have vk' := (random.2.1.2.2.2.1 _ hv _ hk).mp vk
  exact ((random.1 _).mp hv).2 (CantorMass.singleton ez nat power
    ((power _).mpr (fun _ h => h)) (fun z h => (excl z (vk' z h) (sub z h)).elim))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
