import Formalizations.UniversalNull.SpanEvent
import Formalizations.UniversalNull.DominantCell
import Formalizations.UniversalNull.MajorityCone

/-! A rejected step lies inside a dyadic input cell on which its prefix rules out a majority for the target event. -/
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

variable (M : Structure.{u}) in
set_predicate RejectedStep_d / rejectedStep_m (w P B R b A t k C S Y U x) in M :=
  ⟪∃ p s, kpair_sat_l(x,p,s) ∧ ∃ I, dyadicBox_sat_l(w,P,I) ∧ I ⊆ U ∧
    ¬ hasMajority_sat_l(B,R,b,w,Y,I,p) ∧
    ∃ y, slot_sat_l(B,R,b,A,t,k,I,C,y) ∧ entry_sat_l(x,y,S)⟫

include ord top names step gen va vp gb chk inj all ck in
theoremₛ slot_value (slot : sl U x) :
    ∃ s u', KPair_d M x b s ∧ Qval_d M B R B Ω s u' ∧ (Ext).mem u' A' ∧ ex U u' := by
  obtain_dep ⟨_,s,_,xs,_⟩ := slot.2
  have ns : Name_d M B s := ⟨W,((two_step_mem_l step xs).mp slot.1).1,step.closed⟩
  obtain_dep ⟨u',vu⟩ := name_value_l (R := R) (z := B) (U := Ω) ns
  exact ⟨s,u',xs,vu,(two_step_fiber_l ord zf gen step gb va u').mpr ⟨x,b,s,slot.1,gb,xs,vu⟩,
    spans_of_slot Z ord top names ck slot xs step.base _ gen ι chk inj all _ _ vp vu⟩

include ord top names step gen va vt vp gb chk inj all ck in
theoremₛ slot_below (random : rand) (slot : sl U y) (hx : M.mem x C) (xp : KPair_d M x p s)
    (gp : Ω p) (vs : Qval_d M B R B Ω s s') (xy : ent x y S) :
    ∃ u', ex U u' ∧ (Ext).MemberSubset s' u' := by
  obtain_dep ⟨v,u',yv,vu,hu,exp⟩ := slot_value Z ord top names step gen va vp gb ι chk inj all ck slot
  have hs := (two_step_fiber_l ord zf gen step gb va s').mpr ⟨x,p,s,hx,gp,xp,vs⟩
  have rel := ((two_step_le_l step hx slot.1 xp yv).mp xy).2
  exact ⟨u',exp,(random.2.1.2.2.2.1 _ hs _ hu).mp
    ((rel_force_truth_l ord zf gen vs vu vt).mp ⟨p,gp,rel⟩)⟩

include ord gen step reg hy chk in
theoremₛ rejected_half (gp : Ω p) (no : rejects U p)
    (hs : hit Y s') (power : (Ext).IsPowerSetOf P' (ι w)) (exp : ex U u') :
    AtMostHalf_d (pairing ez) (ι w) P' u' s' := by
  apply Classical.byContradiction
  intro maj
  obtain_dep ⟨r,gr,yes⟩ := (witness_in_fiber Z ord step reg gen hy ι chk).mpr
    ⟨s',hs,(majority_iff ez power exp).mpr maj⟩
  obtain_dep ⟨q,gq,qp,qr⟩ := gen.directed p r gp gr
  have hq := (gen.proper _ gq).1
  exact no ⟨q,hq,qp,witness_down ord (gen.proper _ gr).1 hq qr yes⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
