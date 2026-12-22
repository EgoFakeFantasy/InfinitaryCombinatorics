import Formalizations.UniversalNull.RejectGap
import Formalizations.UniversalNull.SurvivingSlot
import Formalizations.UniversalNull.DenseRectangles

/-! The two directions of the dyadic test for an arbitrary regular open of the full iteration. They involve no ground-model restriction on the input section. -/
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

include Z hw py enum onto ord top names pool step big reg ck hy

theoremₛ reject_under_slot (slot : sl U y) (cu : Clopen_d M w P U)
    (hx : M.mem x C) (xy : ent x y S) (no : AvoidsEvent_d M S Y x) :
    ∃ d, Below_d M C S C d x ∧ bad U d := by
  obtain_dep ⟨q,s,xq,sw,hq,_⟩ := (step.conditions x).mp hx
  obtain_dep ⟨Ω,g,gq⟩ := internal_generic_l ord enum onto hq.1 hq.2.1
  have gb := g.upward q b gq step.base hq.2.2
  obtain_dep ⟨e,ch,full,inj⟩ := check_map_l ord zf g gb
  obtain_dep ⟨A',va⟩ := name_value_l (R := R) (z := B) (U := Ω) names.1
  obtain_dep ⟨T',vt⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.1
  obtain_dep ⟨P',vp⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.2.1
  obtain_dep ⟨s',vs⟩ := name_value_l (R := R) (z := B) (U := Ω)
    (show Name_d M B s from ⟨W,sw,step.closed⟩)
  have random := read_full_random Z ord g e hw py names inj full hq.1 gq va vt vp
  obtain_dep ⟨v,exp,sub⟩ := slot_below Z ord top names step g va vt vp gb e ch inj full ck
    random slot hx xq gq vs xy
  exact reject_gap Z hw py enum onto ord top names pool step big reg g va vt vp gb e ch inj full ck
    hy random hx xq gq vs no cu (fun z h => ((exp z).mp (sub _ h)).2)

theoremₛ positive_test (pos : Y ≠ z) :
    ∃ U, DyadicBox_d M w P U ∧ ∀ x, sl U x → ¬ Dense_d M C S C (fun y => bad U y) x := by
  obtain_dep ⟨x,hx,xy⟩ := positive_member Z reg hy pos
  obtain_dep ⟨q,s,xq,sw,hq,_⟩ := (step.conditions x).mp hx
  obtain_dep ⟨Ω,g,gq⟩ := internal_generic_l ord enum onto hq.1 hq.2.1
  have gb := g.upward q b gq step.base hq.2.2
  obtain_dep ⟨e,ch,full,inj⟩ := check_map_l ord zf g gb
  obtain_dep ⟨A',va⟩ := name_value_l (R := R) (z := B) (U := Ω) names.1
  obtain_dep ⟨T',vt⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.1
  obtain_dep ⟨P',vp⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.2.1
  obtain_dep ⟨s',vs⟩ := name_value_l (R := R) (z := B) (U := Ω)
    (show Name_d M B s from ⟨W,sw,step.closed⟩)
  have random := read_full_random Z ord g e hw py names inj full hq.1 gq va vt vp
  have zs := preserves_zfc_l ord Z g
  have hs := (two_step_fiber_l ord zf g step gb va s').mpr ⟨x,q,s,hx,gq,xq,vs⟩
  have dense := ((checked_law Z zs e inj full hw py).2 _ random.2.1.1).1
  obtain_dep ⟨U,box,_,u',exp,maj⟩ := dominant_cell Z hw py zs e inj full random hs
    (CantorMass.full hw P) (fun y h => dense.2 y (((random.1 _).mp hs).1.1 y h))
  exact ⟨U,box,fun _ slot => surviving_slot Z hw py ord top names step big reg g va vt vp gb
    e ch inj full ck hy random ⟨x,q,s,xy,gq,xq,vs⟩ box slot exp maj.1⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
