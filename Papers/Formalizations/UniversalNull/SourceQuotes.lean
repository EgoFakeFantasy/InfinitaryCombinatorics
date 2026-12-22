import Formalizations.UniversalNull.OverlapQuotes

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
variable {B₀ R₀ K₃ H₀ C₀ S₀ f₀ F₀ G₀ k₀ : M.Domain}

def FromQuotes (ord : Cond_order_d M B R B) (w P b t A T x Δ : M.Domain)
    (offer : M.Domain → M.Domain → M.Domain → Prop) : Prop :=
  (∀ n U v, offer n U v → ∃ p, Entry_d M p v Δ) ∧
    ∀ Ω, ∀ gs : Generic_d M B R B Ω, Ω b →
    ∀ ι : M.Domain → (extension_l M zf B R B Ω).Domain,
    (∀ y s, Check_d M b y s → Qval_d M B R B Ω s (ι y)) →
    Function.Injective ι →
    (∀ q v, (extension_l M zf B R B Ω).mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v) →
    ∀ A' T' P', Qval_d M B R B Ω A A' → Qval_d M B R B Ω T T' → Qval_d M B R B Ω t P' →
      SectionQuotes Z ord gs ι w P x A' P' offer

include hw py stage onto in
theoremₛ source_quotes (src : SectionSource_d pairs w P B R D V z Φ Ψ Δ x) :
    ∃ offer, FromQuotes Z ord w P b t A T x Δ offer := by
  obtain_dep ⟨B₀,R₀,b₀,K₃,H₀,o,A₀,T₀,t₀,W₀,C₀,S₀,c₀,f₀,K₀,E₀,F₀,G₀,k₀,Ψ₁,Φ₁,q,h,X,
    old,pq,sec,hom,first,second,xx⟩ := src
  refine ⟨LiftQuote M B₀ R₀ b₀ k₀ t₀ A₀ W₀ X Δ,fun _ _ _ ⟨p,pv,_⟩ => ⟨p,pv⟩,?_⟩
  intro Ω gs gb e chk inj full A' T' P' va vt vp
  have st := stage
  obtain_dep ⟨_,hb,_,_,_,names,_⟩ := st
  have nat := (checked_law Z (preserves_zfc_l ord Z gs) e inj full hw py).1
  have rand := Prefix.read_full_random Z ord gs e hw py names inj full hb gb va vt vp
  exact quotes_over Z hw py ord gs va vt gb stage vp e chk inj full enum onto nat rand
    old pq sec hom first second xx

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
