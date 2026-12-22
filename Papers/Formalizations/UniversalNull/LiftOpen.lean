import Formalizations.UniversalNull.JoinedBound
import Formalizations.UniversalNull.OpenCoreBound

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
    (hom : BooleanZF.Cbh_d pairs K₀ E₀ o D V z h)
    (sub : M.MemberSubset I K₀) (sup : BooleanZF.Bsup_d pairs K₀ E₀ I Y)
    (yy : ent Y y h)
variable {B₀ : M.Domain} (rows : OpenTiles_d pairs w P B₀ K₀ E₀ Φ₁ Ψ₁ L I)
    (cell : ∀ U j j', ent U j Ψ₁ → ent j j' h → ent U j' Ψ)
    {Ξ₀ : M.Domain → Prop} (seen : ∀ p i i', ent p i Φ₁ → ent i i' h →
      ∀ s, hit i' s ↔ (Ext).mem s A' ∧ Ξ₀ p)

include Z hw py ord gen va vt gb stage vp chk inj all onto nat random hom sup rows cell seen in
theoremₛ lifted_open (src : BooleanZF.Cba_d pairs K₀ E₀ o)
    (fc : fn Φ₁ B₀ K₀) (clp : ∀ U j, ent U j Ψ₁ → M.mem j K₀)
    (op : Open_d Ext (ι w) P' O')
    (le : ∀ p U, Ξ₀ p → ent p U L → Clopen_d M w P U → ∀ u', ex U u' → (Ext).MemberSubset u' O')
    (bound : ∃ p i d, Ξ₀ p ∧ ent p i Φ₁ ∧ BooleanZF.Meet_d pairs K₀ E₀ X i d ∧ ent d Y E₀)
    (xx : ent X x h) (hs : hit x s') : Almost_d tar (ι w) P' s' O' := by
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,step,big,_,_,_,_,_,_,reg,alg,_⟩ := st
  obtain_dep ⟨p,i,d,gp,pi,m,dy⟩ := bound
  obtain_dep ⟨u,hu,iu⟩ := hom.function.2.2 _ (fc.output_mem_of_pairMember pi)
  obtain_dep ⟨v,hv,dv⟩ := hom.function.2.2 _ m.1
  obtain_dep ⟨y,hy,yy⟩ := hom.function.2.2 _ sup.1
  have dx := hom.function.output_mem_of_pairMember xx
  have su := (seen p i u pi iu _).mpr ⟨Prefix.fiber_member Z ord step reg gen va gb dx hs,gp⟩
  have cut := hom.meet _ _ _ _ _ _ xx iu dv m
  obtain_dep ⟨a,r,t,av,gr,ar,vt'⟩ :=
    (section_inter Z ord step big reg alg gen va vt gb random.2.2.1 dx hu cut s').mpr ⟨hs,su⟩
  have vy := hom.toBh_d.mono_l pairs src.toBoolean_d alg.toBoolean_d dv yy dy
  exact lifted_open_tiles Z hw py ord gen va vt gb stage vp ι chk inj all enum onto nat random hom sup yy rows cell seen fc clp
    (meas_open ez nat random.2.1.1 op) le ⟨a,r,t,((reg.2.2 _ _).mp vy).2.2 _ av,gr,ar,vt'⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
