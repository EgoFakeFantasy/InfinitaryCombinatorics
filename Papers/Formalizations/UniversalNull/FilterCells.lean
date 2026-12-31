import Formalizations.UniversalNull.StageRead
import Formalizations.UniversalNull.TracePoint
import Formalizations.UniversalNull.StageFilter

/-! Read a stage clopen directly at the second random point via the principal condition. -/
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
open RandomInput
variable {Φ Ψ Λ Ξ Δ Θ Φ₁ Ψ₁ Λ₁ Δ₁ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}
open Forest Insertion Samples.Pricing
variable (ord : Cond_order_d M B R B) (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (alg : BooleanZF.Cba_d pairs D V z)
    (pr : Projection_d pairs C S B R f)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
    (base : Forest.Regular_d M B R K H z) (emb : Embedding_d pairs C f K H z D V F E)
    (cols : StageColumns_d M B R f D Φ)
variable {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω)
local_alias "Ext" => extension_l M zf B R B Ω
local_alias "ez" => preserves_zfc_l ord Z gen
local_alias "tar" => kpair_interpretation_l Ext (And.left ez) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
local_alias "hit" => Prefix.InFiber M Z B R Ω
variable {A' T' P' s' t' u' v' K' H' z' g' X' Y' G' r' Γ : (Ext).Domain}
    (va : Qval_d M B R B Ω A A') (vt : Qval_d M B R B Ω T T') (gb : Ω b)
    (oa : Cond_order_d Ext A' T' A')
variable (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
variable (vp : Qval_d M B R B Ω t P')
    (ι : M.Domain → (Ext).Domain)
    (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
    (inj : Function.Injective ι)
    (all : ∀ q v, (Ext).mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {O' C' L' U' V' : (Ext).Domain}
local_alias "mem'" => image_member_l ι inj all
local_alias "rand" => Full_d tar (ι w) P' A' T'
local_alias "ex" => fun u v => Expand_d (Ext) (ι w) P' (ι u) v
variable (nat : (Ext).IsOmega (ι w)) (random : rand)
variable (part : PositivePart_d M D V z I J)
    {Γ₀ : (Ext).Domain → Prop} (gg : Generic_d Ext A' T' A' Γ₀)
local_alias "atB" => extension_l M zf B R B
variable {N₂ : Structure.{u}} (κ : (Ext).Domain → N₂.Domain)
    (ki : Function.Injective κ) (ka : ∀ a y, N₂.mem y (κ a) ↔ ∃ x, (Ext).mem x a ∧ κ x = y)
    {y₂ : N₂.Domain} (track : Follows κ (ι w) Γ₀ y₂)

include hw py stage gen va vt gb vp chk inj all onto nat random gg ki ka track in
theoremₛ input_clopen (ci : ent U i Ψ) :
    InputFilter Z B R D Ω Γ₀ i ↔ InTree_d N₂ (κ (ι w)) (κ (ι U)) y₂ := by
  have st := stage
  obtain_dep ⟨od,_,top,_,_,names,_,step,big,_,_,_,_,_,_,reg,alg,_,ev,map,_⟩ := st
  obtain ⟨cl,hi,_⟩ := map.2 _ _ ci
  by_cases pos : ∃ x, M.mem x U
  · obtain_dep ⟨x,slot,pr⟩ := stage_slot Z hw py enum onto stage ci pos
    obtain_dep ⟨s,u,xs,vu,hu,eu⟩ := slot_value Z od top names step gen va vp gb ι chk inj all ev.1 slot
    have dense := ((checked_law Z ez ι inj all hw py).2 P' random.2.1.1).1
    have cu := (expand_clopen ez nat dense (check_clopen ι inj all cl) eu).1
    obtain_dep ⟨Y,op,inY,low⟩ := ropen_condition_l (ZFC.models_zf_l ez) random.2.2.1 hu (proper ez hu)
    have pr' : Rpr_d A' T' A' u Y := ⟨op,inY,low⟩
    have eq := principal_hits Z od step big reg gen va vt gb random.2.2.1 pr xs gb vu pr'
    have sub : (Ext).MemberSubset (ι U) P' := fun v h =>
      dense.1 v ((image_subset_iff_l ι inj all).mpr cl.1 v h)
    have test := (reads_closed ez nat random κ ki ka gg track (clopen_closed cu)).trans
      (expand_tree κ ki ka sub eu)
    have hitY := ropen_condition_hit_l (ZFC.models_zf_l ez) random.2.2.1 hu
      (proper ez hu) inY low gg
    refine Iff.trans ?_ (hitY.trans test)
    exact ⟨fun h => h.2.elim fun t a => ⟨t,a.1,(eq t).mp a.2⟩,
      fun ⟨t,gt,ty⟩ => ⟨hi,t,gt,(eq t).mpr ty⟩⟩
  have eq := empty_clopen_event Z hw alg reg.2.1 map ci pos
  apply iff_of_false
  · rintro ⟨_,_,_,x,_,_,xi,_⟩
    exact reg.2.1 x (eq ▸ xi)
  intro h
  obtain_dep ⟨n,_,hn⟩ := hw.1.1
  obtain_dep ⟨v,hv,_⟩ := h _ ((image_member_l κ ki ka).mpr ((mem').mpr hn))
  obtain_dep ⟨a,ha,_⟩ := (ka _ _).mp hv
  obtain_dep ⟨b,hb,_⟩ := (all _ _).mp ha
  exact pos ⟨b,hb⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
