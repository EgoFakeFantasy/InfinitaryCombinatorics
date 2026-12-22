import Formalizations.UniversalNull.OpenStageGround
import Formalizations.UniversalNull.ClopenSections
import Formalizations.UniversalNull.FactorPoint

/-! The positive completion filter evaluated directly from the base filter and the full random filter in its extension. -/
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

def InputFilter (B R D : M.Domain) (Ω : M.Domain → Prop)
    (Γ₀ : (extension_l M zf B R B Ω).Domain → Prop) (Y : M.Domain) :=
  M.mem Y D ∧ ∃ s, Γ₀ s ∧ Prefix.InFiber M Z B R Ω Y s

include reg in
theoremₛ input_filter_iff (Y : M.Domain) :
    InputFilter Z B R D Ω Γ₀ Y ↔
      M.mem Y D ∧ ∃ a, Compose_generic_d M B R B C Ω Γ₀ a ∧ M.mem a Y := by
  constructor
  · rintro ⟨hy,s,gs,x,p,t,xy,gp,xp,vs⟩
    exact ⟨hy,x,⟨(((reg.1 _).mp hy).1 _ xy).1,p,t,s,xp,gp,vs,gs⟩,xy⟩
  rintro ⟨hy,x,⟨_,p,t,s,xp,gp,vs,gs⟩,xy⟩
  exact ⟨hy,s,gs,x,p,t,xy,gp,xp,vs⟩

include stage gen gb va vt part gg in
theoremₛ input_generic : Generic_d M I J I (InputFilter Z B R D Ω Γ₀) := by
  obtain_dep ⟨ord,_,_,_,_,_,_,step,big,_,_,_,_,_,_,reg,_⟩ := stage
  have gc := (two_step_compose_l ord zf gen step big gb va vt gg).1
  have eq := funext fun Y => propext (input_filter_iff Z (Ω := Ω) (Γ₀ := Γ₀) reg Y)
  rw [eq]
  exact completed_filter Z part big reg gc

include stage gen gb va vt gg in
theoremₛ input_column (pi : ent p i Φ) : InputFilter Z B R D Ω Γ₀ i ↔ Ω p := by
  have eq := column_hits Z gen va vt gb stage pi
  refine ⟨fun h => h.2.elim fun s a => ((eq s).mp a.2).2,?_⟩
  intro gp
  obtain_dep ⟨s,gs⟩ := gg.inhabited
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ff,_⟩ := stage
  exact ⟨ff.output_mem_of_pairMember pi,s,gs,(eq s).mpr ⟨(gg.proper s gs).1,gp⟩⟩

include ord step big reg in
theoremₛ recover_input {σ₀ : M.Domain → Prop} (gc : Generic_d M C S C σ₀)
    {A₀ T₀ : (atB (First_generic_d M B R σ₀)).Domain}
    (a₀ : Qval_d M B R B (First_generic_d M B R σ₀) A A₀)
    (t₀ : Qval_d M B R B (First_generic_d M B R σ₀) T T₀) (Y : M.Domain) :
    (M.mem Y D ∧ ∃ x, σ₀ x ∧ M.mem x Y) ↔
      InputFilter Z B R D (First_generic_d M B R σ₀)
        (Second_generic_d M zf B R B (First_generic_d M B R σ₀) σ₀ A₀ T₀) Y := by
  rw [input_filter_iff Z reg]
  have same := two_step_recover_l ord zf step big gc a₀ t₀
  exact and_congr Iff.rfl (exists_congr fun x => and_congr (same x) Iff.rfl)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
