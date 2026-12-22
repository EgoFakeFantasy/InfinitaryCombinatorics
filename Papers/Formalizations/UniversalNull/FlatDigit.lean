import Formalizations.UniversalNull.RateDigits
import Formalizations.UniversalNull.FlatCharge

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
open YesMetaZFC.SetTheory.InnerModel
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (ι₀ : M.Domain → N₁.Domain)
    (inj : Function.Injective ι₀) (full : ∀ q v, N₁.mem v (ι₀ q) ↔ ∃ x, M.mem x q ∧ ι₀ x = v)
local_alias "tar" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l ι₀ inj full (KP.exists_pair kp) Z'.1
local_alias "im" => image_member_l ι₀ inj full

def CostDigit (M : Structure.{u}) (d x n k : M.Domain) : Prop :=
  ∃ r, Entry_d M x r d ∧ Entry_d M n k r

include Z Z' inj full in
theoremₛ cost_digit_image :
    CostDigit N₁ (ι₀ d) (ι₀ x) (ι₀ n) (ι₀ k) ↔ CostDigit M d x n k := by
  constructor
  · rintro ⟨r,xr,nk⟩
    obtain_dep ⟨a,v,av,eq,rfl⟩ := image_entry_pull_l kp Z'.1 ι₀ inj full xr
    obtain rfl := inj eq
    exact ⟨v,av,(edge _ _ _).mpr nk⟩
  rintro ⟨r,xr,nk⟩
  exact ⟨ι₀ r,(edge _ _ _).mp xr,(edge _ _ _).mp nk⟩

include Z' inj full in
theoremₛ cost_digit_agreement
    {r' s' d' t' : N₁.Domain}
    (rd : UnitReal_d tar (ι₀ w) r') (sd : UnitReal_d tar (ι₀ w) s')
    (xr : Entry_d N₁ (ι₀ x) r' d') (ys : Entry_d N₁ (ι₀ y) s' t')
    (cmp : ∀ n, M.mem n w → ∀ i, M.mem i w → ∀ l, M.mem l w →
      CostDigit N₁ d' (ι₀ x) (ι₀ n) (ι₀ i) → CostDigit N₁ t' (ι₀ y) (ι₀ n) (ι₀ l) →
      (∀ a, M.mem a i → M.mem a l ∨ a = l) ∧ (∀ a, M.mem a l → M.mem a i ∨ a = i)) :
    ValueEq_d N₁ r' s' := by
  have near n i k (ni : Entry_d N₁ n i r') (nk : Entry_d N₁ n k s') :
      (∀ j, N₁.mem j i → N₁.mem j k ∨ j = k) ∧
      (∀ j, N₁.mem j k → N₁.mem j i ∨ j = i) := by
    obtain_dep ⟨m,hm,rfl⟩ := (full _ _).mp (rd.1.input_mem_of_pairMember ni)
    obtain_dep ⟨a,ha,rfl⟩ := (full _ _).mp (rd.1.output_mem_of_pairMember ni)
    obtain_dep ⟨l,hl,rfl⟩ := (full _ _).mp (sd.1.output_mem_of_pairMember nk)
    have close := cmp _ hm _ ha _ hl ⟨r',xr,ni⟩ ⟨s',ys,nk⟩
    constructor
    · intro j hj
      obtain ⟨u,hu,rfl⟩ := (full _ _).mp hj
      exact (close.1 _ hu).imp (im).mpr (congrArg ι₀)
    intro j hj
    obtain ⟨u,hu,rfl⟩ := (full _ _).mp hj
    exact (close.2 _ hu).imp (im).mpr (congrArg ι₀)
  exact ⟨fun _ _ _ p q => (near _ _ _ p q).1,fun _ _ _ q p => (near _ _ _ p q).2⟩

include od hw py gen gb stage part vals flat sv gg nt in
theoremₛ flat_digit (j : M.Domain → (outM).Domain)
    (cj : ∀ x a, Check_d M C x a → Qval_d M I J I input a (j x))
    {d : (outM).Domain} (ud : Qval_d M I J I input u d)
    {B' T₁' : (firstM).Domain}
    (truth : TruthDigits_d firstM (ι w) Q' L' P' v' (ι Y) B' T₁')
    (hx : M.mem x Y) (hn : M.mem n w) (hi : M.mem i w)
    (digit : CostDigit outM d (j x) (j n) (j i)) :
    ShownDigit firstM Ξ T₁' (ι x) (ι n) (ι i) := by
  obtain_dep ⟨_,_,rnd⟩ := factor_random Z hw py gen gb stage ι vals
  have second := rnd.2.2.1
  have hp := rnd.2.1.2.1
  have high := rnd.2.2.2.2
  obtain_dep ⟨q,gq⟩ := gg.inhabited
  have gp := gg.upward _ _ gq hp (high _ (gg.proper _ gq).1)
  obtain_dep ⟨r,cr,rf,ri⟩ := check_map_l second (ZFC.models_zf_l ez) gg gp
  obtain_dep ⟨a,va⟩ := name_value_l (R := L') (z := Q') (U := Ξ) nt.1
  obtain_dep ⟨m,rel,mi,mo,base,img⟩ := flat_stage_value Z od gen gb ι second gg stage part vals flat sv va
  obtain rfl := qval_unique_l ud img
  have gi := input_generic Z gen vals.2.2.2.1 vals.2.2.2.2.1 gb stage part gg
  obtain ⟨oi,hc,high₁⟩ := full_stage_order Z stage part
  obtain_dep ⟨i₀,ii⟩ := gi.inhabited
  have gc := gi.upward _ _ ii hc (high₁ _ (gi.proper _ ii).1)
  have same x : j x = m (r (ι x)) := (gval_check_map_l oi zf gi gc j cj _ _).mp
    ((base _ _).mp ((gval_check_map_l second (ZFC.models_zf_l ez) gg gp r cr _ _).mpr rfl))
  have Z₂ := preserves_zfc_l second ez gg
  have Z₃ := preserves_zfc_l oi Z gi
  have mf : ∀ x y, (outM).mem y (m x) ↔ ∃ p, (extension_l firstM (ZFC.models_zf_l ez) Q' L' Q' Ξ).mem p x ∧
      m p = y := by
    intro x y
    obtain_dep ⟨p,rfl⟩ := mo y
    exact (rel _ _).symm.trans ⟨fun px => ⟨p,px,rfl⟩,fun ⟨q,qx,eq⟩ => mi eq ▸ qx⟩
  rw [same,same,same] at digit
  have dig := (cost_digit_image Z₂ Z₃ m mi mf).mp digit
  have mem {x y} : (firstM).mem (ι x) (ι y) ↔ M.mem x y :=
    image_member_l ι vals.2.1 vals.2.2.1
  obtain_dep ⟨X,_,mk,_⟩ := truth.1 _ (mem.mpr hx) _ (mem.mpr hn) _ (mem.mpr hi)
  exact ⟨X,mk,(read_true_digit ez second gg hp high truth r cr ri rf va (mem.mpr hx)
    (mem.mpr hn) (mem.mpr hi) mk).mp dig⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
