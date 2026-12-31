import Formalizations.UniversalNull.MarkedScale
import Formalizations.UniversalNull.ChangeControl

/-! One positive mark below the chart range yields one scale working simultaneously at all intersecting marks of the transformed event. -/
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
open BooleanZF
variable {χ : M.Domain} (change : InputChange_d pairs P D V z Φ Ψ g r χ)
open Samples Samples.Mesh Samples.Average Birth
variable (actual : ActualTable_d zf w B R b W t A T D F z V K Q X₀)
local_alias "meetMark" => fun I => ∃ p, Ω p ∧ M.mem p I
variable (chart : PrefixChart_d pairs w P n a U h l A₀ g) (ar : ent A₀ r Ψ)

variable (M : Structure.{u}) in
set_predicate MarkFloor_d / markFloor_m (w T x L) in M :=
  ⟪∃ n ∈ w, ∀ k ∈ w, ∀ Y, Pricing.mark_sat_l(T,x,n,k,Y) →
    (∃ p ∈ L, p ∈ Y) → ∃ i, i ∈ k⟫

include Z hw py stage onto change actual chart ar in
theoremₛ mark_floor (xy : ent X Y V) (xr : ent X r V) (yy : ent Y y χ)
    (m : Mesh Z hw) (hd : M.mem d w) (pos : ∃ i, M.mem i d) (mark : Mark_d M X₀ X m.val d L) :
    MarkFloor_d M w X₀ y L := by
  obtain_dep ⟨j,hj,modulus⟩ := chart.2.2.1.2.2 _ (m+1+1+1+1).mem
  let u : Mesh Z hw := ⟨j,hj⟩
  let c₀ := (u+1).val
  obtainₛ I,pt := ⟪𝒫(c₀)⟫
  have ft := small_words Z hw (u+1).mem pt
  refine ⟨_,(testScale Z hw ft).mem,?_⟩
  rintro v hv L' mark' ⟨p,pl,pl'⟩
  have st := stage
  obtain_dep ⟨ord,hb,top,base,_,names,_,_,_,_,_,_,_,_,_,reg,_⟩ := st
  have hx := ((reg.2.2 _ _).mp xy).1
  have tab : Pricing.Table_d M w D K X₀ := by
    obtain_dep ⟨_,_,_,_,_,_,_,tab⟩ := actual
    exact tab
  have hp := (((base.1 _).mp (mark_mem tab hx m.mem hd mark)).1 _ pl).1
  obtain_dep ⟨Ω,gen,gp⟩ := internal_generic_l ord enum onto hp (proper Z hp)
  have gb := gen.upward _ _ gp hb (top _ hp)
  obtain_dep ⟨e,ce,ef,ei⟩ := check_map_l ord zf gen gb
  obtain_dep ⟨A',va⟩ := name_value_l (R := R) (z := B) (U := Ω) names.1
  obtain_dep ⟨T',vt⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.1
  obtain_dep ⟨P',vp⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.2.1
  have nat := (checked_law Z (preserves_zfc_l ord Z gen) e ei ef hw py).1
  have rand' := Prefix.read_full_random Z ord gen e hw py names ei ef hb gb va vt vp
  by_contra no
  obtain_dep ⟨O',err,small⟩ := marked_zero Z hw ord gen va vt gb stage vp e ce ei ef nat rand' actual
    (change.1.function.output_mem_of_pairMember yy) u pt ft hv mark' ⟨p,gp,pl'⟩
    (fun i h => no ⟨i,h⟩)
  obtain_dep ⟨V',ev,cov⟩ := change_control Z hw py ord gen va vt gb stage vp e ce ei ef enum onto
    nat rand' change chart ar (m+1+1+1+1).mem hj modulus yy err small
  apply marked_nonzero Z hw ord gen va vt gb stage vp e ce ei ef nat rand' actual hx m hd mark
    ⟨p,gp,pl⟩ pos ev
  rintro s ⟨v,q,t',vx,gq,vt',vs⟩
  exact cov s ⟨v,q,t',((reg.2.2 _ _).mp xy).2.2 _ vx,gq,vt',vs⟩
    ⟨v,q,t',((reg.2.2 _ _).mp xr).2.2 _ vx,gq,vt',vs⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
