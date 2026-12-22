import Formalizations.UniversalNull.PartDigits

/-! An exact digit event for a flattened name pulls back to the corresponding digit event for the second forcing. -/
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

variable (nu : NamedCharge_d M w I J C Y L o u) (partRead : PartRead Z w I J C u Y D U)
    {B' T₁' : (firstM).Domain} (truth : TruthDigits_d firstM (ι w) Q' L' P' v' (ι Y) B' T₁')
    (hx : M.mem x Y) (hn : M.mem n w) (hi : M.mem i w)
open YesMetaZFC.SetTheory.InnerModel

include od onto in
theoremₛ open_test_le (hx : Ropen_d B R B X) (hy : Ropen_d B R B Y)
    (test : ∀ Γ, Generic_d M B R B Γ → (∃ p, Γ p ∧ M.mem p X) → ∃ q, Γ q ∧ M.mem q Y) :
    M.MemberSubset X Y := by
  intro p px
  have hp := hx.1 p px
  apply hy.2.2 _ hp.1 hp.2
  intro q qp
  obtain_dep ⟨Γ,gs,gq⟩ := internal_generic_l od enum onto qp.1 qp.2.1
  obtain_dep ⟨a,ga,ay⟩ := test Γ gs ⟨q,gq,hx.2.1 _ _ hp.1 qp px⟩
  obtain_dep ⟨r,gr,rq,ra⟩ := gs.directed _ _ gq ga
  have hr := gs.proper _ gr
  exact ⟨r,⟨hr.1,hr.2,rq⟩,hy.2.1 _ _ (gs.proper _ ga).1 ⟨hr.1,hr.2,ra⟩ ay⟩

include hw py od gen gb gg stage part vals flat sv nt nu partRead truth hx hn hi in
theoremₛ flat_occurrence (mx : Mark_d M U x n i X)
    {Y' : (firstM).Domain} (my : Mark_d firstM T₁' (ι x) (ι n) (ι i) Y') :
    input X ↔ ∃ q, Ξ q ∧ (firstM).mem q Y' := by
  have gi := input_generic Z gen vals.2.2.2.1 vals.2.2.2.2.1 gb stage part gg
  obtain ⟨oi,hc,high⟩ := full_stage_order Z stage part
  obtain_dep ⟨q,gq⟩ := gi.inhabited
  have gc := gi.upward _ _ gq hc (high _ (gi.proper _ gq).1)
  obtain_dep ⟨j,cj,jf,ji⟩ := check_map_l oi zf gi gc
  obtain_dep ⟨d,ud⟩ := name_value_l (R := J) (z := I) (U := input) nu.1
  have val := partRead.2 _ gi j cj ji jf d ud _ hx _ hn _ hi _ mx
  have direct {i} (hi : M.mem i w) := flat_digit Z hw py od gen gb ι gg stage part vals flat sv nt j cj ud truth hx hn hi
  have mem {a b} : (firstM).mem (ι a) (ι b) ↔ M.mem a b :=
    image_member_l ι vals.2.1 vals.2.2.1
  constructor
  · intro gx
    obtain_dep ⟨V,mv,r⟩ := direct hi (val.mpr gx)
    obtain_dep ⟨W,_,_,one⟩ := truth.1 _ (mem.mpr hx) _ (mem.mpr hn) _ (mem.mpr hi)
    exact ((one _ mv).symm.trans (one _ my)) ▸ r
  intro gy
  have cost := read_charge Z oi gi hc high j cj nu ud
  have own {a b} : (outM).mem (j a) (j b) ↔ M.mem a b := image_member_l j ji jf
  obtain_dep ⟨r,_,xr⟩ := cost.1.choose_spec.2.2.2 _ (own.mpr hx)
  obtain_dep ⟨v,hv,nv⟩ := (cost.2.1 _ _ xr).1.1.2.2 _ (own.mpr hn)
  obtain_dep ⟨k,hk,rfl⟩ := (jf _ _).mp hv
  obtain_dep ⟨V,mv,gv⟩ := direct hk ⟨r,xr,nv⟩
  obtain_dep ⟨_,_,rnd⟩ := factor_random Z hw py gen gb stage ι vals
  have second := rnd.2.2.1
  have hp := rnd.2.1.2.1
  have roof := rnd.2.2.2.2
  obtain_dep ⟨a,ga⟩ := gg.inhabited
  obtain_dep ⟨e,ce,ef,ei⟩ := check_map_l second (ZFC.models_zf_l ez) gg
    (gg.upward _ _ ga hp (roof _ (gg.proper _ ga).1))
  obtain_dep ⟨f,vf⟩ := name_value_l (R := L') (z := Q') (U := Ξ) nt.1
  have rd {v W} (hv : (firstM).mem v (ι w)) (mm : Mark_d firstM T₁' (ι x) (ι n) v W) :=
    read_true_digit ez second gg hp roof truth e ce ei ef vf (mem.mpr hx) (mem.mpr hn) hv mm
  obtain ⟨s,xs,ns⟩ := (rd (mem.mpr hi) my).mpr gy
  obtain ⟨t,xt,nt'⟩ := (rd (mem.mpr hk) mv).mpr gv
  have charge := read_charge ez second gg hp roof e ce nt vf
  obtain rfl := charge.1.choose_spec.2.1.2 _ _ _ xs xt
  have eq := vals.2.1 (ei ((charge.2.1 _ _ xs).1.1.1.2 _ _ _ ns nt'))
  exact val.mp ⟨r,xr,eq.symm ▸ nv⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
