import Formalizations.UniversalNull.SharedGround
import Formalizations.UniversalNull.StableRandomRule

/-! Projection of the intersection of two events with a common full random input contains a rectangle through each compatible first condition. -/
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

theoremₛ source_mem (src : SectionSource_d pairs w P B R D V z Φ Ψ Δ x) :
    M.mem x D ∧ ∀ i u, ent i u Δ → M.mem u B := by
  obtain_dep ⟨B₀,R₀,b₀,K₃,H₀,o,A₀,T₀,t₀,W₀,C₀,S₀,c₀,f₀,K₀,E₀,F₀,G₀,k₀,Ψ₁,Φ₁,q,h,X,
    _,_,sec,hom,_,_,xx⟩ := src
  exact ⟨hom.function.output_mem_of_pairMember xx,fun _ _ => sec.1.output_mem_of_pairMember⟩

theoremₛ stable_source
    (old : RandomStage_d pairs w P B₀ R₀ b₀ K₃ H₀ z A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ K₀ E₀ F₀ G₀ k₀ Ψ₁ Φ₁)
    (pq : Projection_d pairs B R B₀ R₀ q)
    (sec : Section_d pairs B R B₀ R₀ q Δ)
    (stable : StableRandom_d pairs w B₀ R₀ b₀ B R q C₀ K₀ E₀ Φ₁ Ψ₁ C D V Φ Ψ z a₀ a₁ h p I)
    (xx : ent X x h) : SectionSource_d pairs w P B R D V z Φ Ψ Δ x := by
  obtain_dep ⟨_,_,_,_,_,_,hom,_,_,_,im,_,_,send,cell⟩ := stable
  exact ⟨B₀,R₀,b₀,K₃,H₀,z,A₀,T₀,t₀,W₀,C₀,S₀,c₀,f₀,K₀,E₀,F₀,G₀,k₀,Ψ₁,Φ₁,q,h,X,
    old,pq,sec,hom,fun _ _ _ _ pv pi vu => ((im _ _).mp (send Δ sec _ _ _ _ pv pi vu)).2,cell,xx⟩

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate SharedProjection_d / sharedProjection_m () bound in M using I₀ :=
  ⟪∀ w P B R b K H z A T t W C S c f D V F E k Ψ Φ Δ Θ x y d,
    Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    randomStage_sat_l(w,P,B,R,b,K,H,z,A,T,t,W,C,S,c,f,D,V,F,E,k,Ψ,Φ) →
    sectionSource_sat_l(w,P,B,R,D,V,z,Φ,Ψ,Δ,x) → sectionSource_sat_l(w,P,B,R,D,V,z,Φ,Ψ,Θ,y) →
    BooleanZF.meet_sat_d(D,V,x,y,d) →
    ∀ a ∈ d, ∀ r, entry_sat_l(a,r,f) →
    ∃ i j u v l, entry_sat_l(i,u,Δ) ∧ entry_sat_l(j,v,Θ) ∧ l ∈ B ∧
      entry_sat_l(l,r,R) ∧ entry_sat_l(l,u,R) ∧ entry_sat_l(l,v,R) ∧
      ∀ p ∈ B, entry_sat_l(p,u,R) → entry_sat_l(p,v,R) →
        ∃ a' ∈ d, ∃ t', entry_sat_l(a',t',f) ∧ entry_sat_l(t',p,R)⟫

theoremₛ shared_projection (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    SharedProjection_d pairs := by
  intro w P B R b K H z A T t W C S c f D V F E k Ψ Φ Δ Θ x y d hw py stage sx sy m a ad r ar
  have ord := stage.1
  obtain ⟨hx,lmem⟩ := source_mem Z sx
  obtain ⟨hy,rmem⟩ := source_mem Z sy
  obtain ⟨left,ql⟩ := source_quotes Z hw py ord stage enum onto sx
  obtain ⟨right,qr⟩ := source_quotes Z hw py ord stage enum onto sy
  obtain_dep ⟨n,U,W',u,v,l,hn,cu,cw,lq,rq,gap,hl,lr,lu,lv⟩ :=
    pin_overlap Z hw py ord stage enum onto ql qr hx hy m ad ar
  obtain_dep ⟨i,iu⟩ := ql.1 _ _ _ lq
  obtain_dep ⟨j,jv⟩ := qr.1 _ _ _ rq
  exact ⟨i,j,u,v,l,iu,jv,hl,lr,lu,lv,fun _ =>
    below_overlap Z hw py ord stage enum onto ql qr hx hy m hn cu cw lq rq gap
      (lmem _ _ iu) (rmem _ _ jv)⟩

def sharedProjection : Sentence := ⟨sharedProjection_m,sharedProjection_m_freeClosed⟩

theoremₛ derives_sharedProjection : Derives ZFC sharedProjection := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (sharedProjection_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (shared_projection z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
