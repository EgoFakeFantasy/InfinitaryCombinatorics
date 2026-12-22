import Formalizations.UniversalNull.MappedInput
import Formalizations.UniversalNull.CopiedCharge
import Formalizations.UniversalNull.ChainAgreement

/-! The actual charge, including its real-valued entries, agrees on the old column. Only internal naturals and old arguments need to agree under the two embeddings. -/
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
open Forest Insertion BooleanZF
variable {Φ Ψ Λ : M.Domain} {Ω : M.Domain → Prop}
    (od : Cond_order_d M B R B) (gen : Generic_d M B R B Ω)
    (gb : Ω b)
    (step : Two_step_d M B R B b A T W C S) (oc : Cond_order_d M C S C)
local_alias "firstM" => extension_l M zf B R B Ω
variable (ι : M.Domain → (firstM).Domain)
    (chk : ∀ x s, Check_d M b x s → Qval_d M B R B Ω s (ι x))
    {Q' L' P' : (firstM).Domain}
    (va : Qval_d M B R B Ω A Q') (vt : Qval_d M B R B Ω T L')
    (ord : Cond_order_d firstM Q' L' Q')
    {Ξ : (firstM).Domain → Prop} (gg : Generic_d firstM Q' L' Q' Ξ)
local_alias "twoM" => extension_l firstM (preserves_zf_l od zf gen) Q' L' Q' Ξ
local_alias "both" => Compose_generic_d M B R B C Ω Ξ
local_alias "jointM" => extension_l M zf C S C both
variable (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (vals : FactorValue Z B R b A T t Ω ι Q' L' P')
local_alias "input" => InputFilter Z B R D Ω Ξ
local_alias "outM" => extension_l M zf I J I input
local_alias "pform" => fun {N : Structure.{u}} (zz : N.Models ZFC) =>
  kpair_interpretation_l N zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
open Samples Samples.Pricing Samples.Disintegration
local_alias "ez" => preserves_zfc_l od Z gen
local_alias "jointord" => (full_stage_order Z stage part).1
variable (flat : FlatStage_d pairs B R C S D V z I J s u)
    {v' : (firstM).Domain} (sv : Qval_d M B R B Ω s v')
    (nt : NamedCharge_d firstM (ι w) Q' L' P' (ι Y) (ι L) (ι o) v')
variable (sec : ProjectSection_d pairs I J B R l Φ)
    (map : Nmap_d M Φ σ v)
    (nu : NamedCharge_d M w B R b Y L o σ)
    (e : M.Domain → (outM).Domain)
    (ce : ∀ x a, Check_d M C x a → Qval_d M I J I input a (e x))
    {σ' : (firstM).Domain} (vσ : Qval_d M B R B Ω σ σ')

include hw py gen gb gg stage part vals flat sv sec map nu ce vσ in
theoremₛ flat_agrees {a : (firstM).Domain} (check : Check_d firstM P' σ' a)
    (ag : NamedAgreement_d firstM Q' L' P' a (ι j) v')
    {x' y' : (outM).Domain} (vx : Qval_d M I J I input v x') (uy : Qval_d M I J I input u y') :
    Agrees_d outM x' (e j) y' := by
  have Z₁ := preserves_zfc_l stage.1 Z gen
  obtain_dep ⟨_,_,rnd⟩ := factor_random Z hw py gen gb stage ι vals
  have second := rnd.2.2.1
  have hp := rnd.2.1.2.1
  have high := rnd.2.2.2.2
  obtain_dep ⟨q,gq⟩ := gg.inhabited
  have gp := gg.upward _ _ gq hp (high _ (gg.proper _ gq).1)
  obtain_dep ⟨r,cr,rf,ri⟩ := check_map_l second (ZFC.models_zf_l Z₁) gg gp
  obtain_dep ⟨y,vy⟩ := name_value_l (R := L') (z := Q') (U := Ξ) ag.2.1
  have agree := read_agreement Z₁ second hp high ag _ gg r cr ri rf _ _ (cr _ _ check) vy
  obtain_dep ⟨m,rel,mi,mo,base,img⟩ := flat_stage_value Z stage.1 gen gb ι second gg stage part vals flat sv vy
  obtain_dep ⟨l₀,li,lf,over,read⟩ := mapped_input Z gen gb ι gg stage part vals sec e ce
  obtain ⟨oi,hc,hi⟩ := full_stage_order Z stage part
  have gi := input_generic Z gen vals.2.2.2.1 vals.2.2.2.2.1 gb stage part gg
  obtain_dep ⟨i,ii⟩ := gi.inhabited
  have gc := gi.upward _ _ ii hc (hi _ (gi.proper _ ii).1)
  have Z₂ := preserves_zfc_l second Z₁ gg
  have Z₃ := preserves_zfc_l oi Z gi
  have mf : ∀ x y, (outM).mem y (m x) ↔ ∃ p, (extension_l firstM (ZFC.models_zf_l Z₁) Q' L' Q' Ξ).mem p x ∧
      m p = y := by
    intro x y
    obtain_dep ⟨p,rfl⟩ := mo y
    exact (rel _ _).symm.trans ⟨fun px => ⟨p,px,rfl⟩,fun ⟨q,qx,eq⟩ => mi eq ▸ qx⟩
  have same x : e x = m (r (ι x)) := (gval_check_map_l oi zf gi gc e ce _ _).mp
    ((base _ _).mp ((gval_check_map_l second (ZFC.models_zf_l Z₁) gg gp r cr _ _).mpr rfl))
  have through : ∀ x y, (outM).mem y (m (r x)) ↔ ∃ a, (firstM).mem a x ∧ (m ∘ r) a = y := by
    intro x y
    rw [mf]
    constructor
    · rintro ⟨p,px,rfl⟩
      obtain_dep ⟨a,ax,rfl⟩ := (rf _ _).mp px
      exact ⟨a,ax,rfl⟩
    rintro ⟨a,ax,rfl⟩
    exact ⟨r a,(rf _ _).mpr ⟨a,ax,rfl⟩,rfl⟩
  have copy x y (hy : (firstM).mem y (ι x)) : l₀ y = (m ∘ r) y := by
    obtain_dep ⟨a,_,rfl⟩ := (vals.2.2.1 _ _).mp hy
    exact (over a).trans (same a)
  have old := read_charge Z stage.1 gen stage.2.1 stage.2.2.1 ι vals.1 nu vσ
  have eq := copied_charge Z₁ Z₃ l₀ (m ∘ r) li (mi.comp ri) lf through old (copy _) (copy _)
  rw [qval_unique_l vx (read _ _ _ vσ map),eq,same,qval_unique_l uy img]
  exact transfer_agreement Z₂ Z₃ m mi mf agree

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
