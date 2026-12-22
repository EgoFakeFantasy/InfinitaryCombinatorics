import Formalizations.UniversalNull.CoverageFloor
import Formalizations.UniversalNull.CompressionLoss

/-! The lower bound for a nonempty old clopen holds on every base condition. It is uniform over all marks and all later choices of the base charge. -/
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


open Prefix Support

include hw py stage actual onto in
theoremₛ slot_floor (ui : ent U i Ψ) (ne : ∃ x, M.mem x U) (L : M.Domain) :
    MarkFloor_d M w X₀ i L := by
  have st := stage
  obtain_dep ⟨ord,hb,top,base,_,names,_,_,_,_,_,_,_,_,_,_,_,_,_,cm,_⟩ := st
  obtain ⟨cu,hi,_⟩ := cm.2 _ _ ui
  have tab : Pricing.Table_d M w D K X₀ := by
    obtain_dep ⟨_,_,_,_,_,_,_,tt⟩ := actual
    exact tt
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtain_dep ⟨n,hn,_,large⟩ := room_to_shrink Z hw py cu ne ho
  obtain_dep ⟨j,nj,hj⟩ := hw.1.2 _ hn
  let u : Mesh Z hw := ⟨j,hj⟩
  let N := (u+1).val
  obtainₛ I,pt := ⟪𝒫(N)⟫
  have ft := small_words Z hw (u+1).mem pt
  refine ⟨_,(testScale Z hw ft).mem,?_⟩
  rintro v hv L' mk ⟨q,_,ql'⟩
  have hq := (((base.1 _).mp (mark_mem tab hi (testScale Z hw ft).mem hv mk)).1 _ ql').1
  obtain_dep ⟨Ω,gen,gq⟩ := internal_generic_l ord enum onto hq (proper Z hq)
  have gb := gen.upward _ _ gq hb (top _ hq)
  obtain_dep ⟨e,ce,ef,ei⟩ := check_map_l ord zf gen gb
  obtain_dep ⟨A',va⟩ := name_value_l (R := R) (z := B) (U := Ω) names.1
  obtain_dep ⟨T',vt⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.1
  obtain_dep ⟨P',vp⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.2.1
  have zz := preserves_zfc_l ord Z gen
  have law := checked_law Z zz e ei ef hw py
  have rand' := Prefix.read_full_random Z ord gen e hw py names ei ef hb gb va vt vp
  by_contra no
  obtain_dep ⟨O',err,small⟩ := marked_zero Z hw ord gen va vt gb stage vp e ce ei ef law.1 rand' actual
    hi u pt ft hv mk ⟨q,gq,ql'⟩ (fun i h => no ⟨i,h⟩)
  have power := rand'.2.1.1
  obtain_dep ⟨U',exp,cl,tr,pos,_⟩ := (law.2 P' power).2 (e U) (check_clopen e ei ef cu)
  obtain_dep ⟨x,xu⟩ := ne
  have hu := (rand'.1 U').mpr ⟨meas_open zz law.1 power (open_of_clopen cl),
    pos.mpr ⟨e x,(image_member_l e ei ef).mpr xu⟩⟩
  have vote := (clopen_hits Z hw py ord gen va vt gb stage vp e ce ei ef enum onto law.1 rand' ui
    ⟨x,xu⟩ exp U').mpr ⟨hu,almost_incl zz law.1 P' (fun _ h => h)⟩
  obtain_dep ⟨T',et,miss⟩ := small _ vote _ ((image_member_l e ei ef).mpr hj)
  obtain_dep ⟨S',es,cov⟩ := error_add zz law.1 power ((image_member_l e ei ef).mpr hj)
    ((image_member_l e ei ef).mpr nj.predecessor_mem) et err
  apply large
  apply (check_tiny Z zz e ei ef hw law.1 py cu.1
    (fun y hy => (tr _ ((image_member_l e ei ef).mpr hy)).trans (image_member_l e ei ef)) hn).mp
  apply es.2 _ cl
  intro y hy
  by_cases h : (extension_l M zf B R B Ω).mem y O'
  · exact (cov _).mpr (.inr h)
  exact (cov _).mpr (.inl (miss _ hy h))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
