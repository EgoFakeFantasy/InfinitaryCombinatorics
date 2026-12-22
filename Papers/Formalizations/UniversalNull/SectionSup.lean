import Formalizations.UniversalNull.SectionJoin
import Formalizations.UniversalNull.StageSlot
import Formalizations.UniversalNull.SectionBase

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

include Z stage gen va vt gb in
theoremₛ column_hits (pi : ent p i Φ) (s : (Ext).Domain) :
    hit i s ↔ (Ext).mem s A' ∧ Ω p := by
  obtain_dep ⟨ord,_,_,base,_,_,_,step,big,_,_,_,_,pr,coord,_,_,emb,_,_,_,_,read⟩ := stage
  obtain_dep ⟨hp,U,rep,ui⟩ := (read _ _).mp pi
  exact (section_base Z ord step big pr coord base emb gen va vt gb ui s).trans
    (and_congr Iff.rfl (ropen_condition_hit_l zf ord hp (proper Z hp) rep.2.1 rep.2.2 gen))

include Z big reg in
theoremₛ sup_dense (sub : M.MemberSubset I D) (sup : BooleanZF.Bsup_d pairs D V I L)
    (un : ∀ x, M.mem x U ↔ ∃ d, M.mem d I ∧ M.mem x d) :
    ∀ x, M.mem x L → Dense_d M C S C (fun v => M.mem v U) x := by
  obtain_dep ⟨J,op,cut⟩ := ropen_closure_l zf big U
  have hj := (reg.1 _).mpr op
  have lj : ent L J V := by
    apply sup.2.2 J hj
    intro d hd
    have h := sub _ hd
    have o := (reg.1 _).mp h
    refine (reg.2.2 _ _).mpr ⟨h,hj,?_⟩
    intro x xd
    have xc := o.1 _ xd
    exact (cut x).mpr ⟨xc.1,xc.2,fun y yx => ⟨y,below_refl_l big yx.1 yx.2.1,
      (un _).mpr ⟨d,hd,o.2.1 _ _ xc.1 yx xd⟩⟩⟩
  exact fun x hx => ((cut _).mp (((reg.2.2 _ _).mp lj).2.2 _ hx)).2.2

include ord step big reg gen va vt gb in
theoremₛ section_sup (sub : M.MemberSubset I D) (sup : BooleanZF.Bsup_d pairs D V I L)
    (hs : hit L s') :
    ∃ v, Below_d (Ext) A' T' A' v s' ∧ ∃ d, M.mem d I ∧ hit d v := by
  obtainₛ U,un := ⟪⋃ I⟫
  obtain_dep ⟨v,vs,x,p,s,xu,gp,xp,sv⟩ := section_dense Z ord step big gen va vt gb hs
    (fun _ h => (((reg.1 _).mp sup.1).1 _ h).1) (sup_dense Z big reg sub sup un)
  obtain_dep ⟨d,hd,xd⟩ := (un _).mp xu
  exact ⟨v,vs,d,hd,x,p,s,xd,gp,xp,sv⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
