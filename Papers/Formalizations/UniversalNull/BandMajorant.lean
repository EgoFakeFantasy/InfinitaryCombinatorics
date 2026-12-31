import Formalizations.UniversalNull.MeanMajorant
import Formalizations.UniversalNull.CheckedBand

/-! A masked section with digit control outside a locally null part of the mask is dominated by the comparison price. -/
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
open Samples Samples.Pricing Samples.Average Samples.Mesh Birth BooleanZF
variable {α₀ β₀ γ₀ β₁ α₁ τ₀ τ₁ χ φ Ω : M.Domain}
open Forest Insertion Samples.Disintegration RandomInput
variable (ba : Boolean_d pairs B S z) (ch : Charge_d pairs w B S z σ)
    (tr : Trials_d pairs w J I H) (ultra : FilterZF.Maximal_d (ℳ := M) I H)

include hw ba ch in
theoremₛ band_majorant (op : OrderedOpens_d M S z)
    (int : SectionIntegral_d pairs w B S z σ T f)
    (hy : M.mem Y B) (neg : Imp_d pairs B S Y z N)
    (hr : UnitReal_d pairs w r) (dt : ent d t f)
    (test : ∀ n : Mesh Z hw, ∃ a : Mesh Z hw, ∃ U V W, a ≤ digit hr n + 1 ∧ M.mem U B ∧
      Imp_d pairs B S U z V ∧ Meet_d pairs B S Y V W ∧ ¬ ChargeHit_d M σ W ∧
      MaskedBand_d M w T d n.val a.val U Y N) : ValueLE_d M t r := by
  obtain_dep ⟨J,I,H,F,pan,tr,ultra,agree,cols⟩ := int
  obtain_dep ⟨h,col,mt⟩ := cols _ _ dt
  obtain_dep ⟨_,_,_,ff,lim⟩ := limits_exist Z hw ultra B F
  apply mean_majorant Z hw tr ultra col.1 mt hr (1+1)
  intro n
  obtain_dep ⟨a,U,V,W,ar,hu,un,w,zero,band⟩ := test n
  obtain_dep ⟨X,wx⟩ := ba.imp _ _ w.1 ba.bot_mem
  obtain_dep ⟨u,_,xu⟩ := ch.1.choose_spec.2.2.2 _ wx.1
  obtain_dep ⟨s,_,xs⟩ := ff.2.2 _ wx.1
  refine ⟨X,u,s,lim _ _ xs,(agree _ _ _ xu (lim _ _ xs)).1,(ch.2.1 _ _ xu).1,
    full_off_null Z hw ba ch w.1 zero wx xu n,?_⟩
  rintro j hj ⟨L,jl,xl⟩
  have st := pan.choose_spec.2.2 _ _ jl
  have rd := reading_at Z col hj jl
  obtain_dep ⟨A,al,mk⟩ := (rd.2 _ n.mem _ (digit rd.1 n).mem).mp (digit_entry rd.1 n)
  have ans := band _ (digit rd.1 n).mem A mk
  by_cases yl : M.mem Y L
  · have ul : M.mem U L := by
      by_contra no
      have vl := (st.2.2.2 _ hu _ un).mpr no
      exact (st.2.2.2 _ w.1 _ wx).mp xl ((st.2.2.1 _ hy _ un.1 _ w).mpr ⟨yl,vl⟩)
    have near := close_band Z hw a (digit rd.1 n) (ans.1 (three_open_votes Z op st al ul yl))
    rw [← add_assoc]
    exact le_trans near.1 (add_le_add_left ar 1)
  have nl := (st.2.2.2 _ hy _ neg).mpr yl
  obtain_dep ⟨p,pa,pn,_⟩ := three_open_votes Z op st al nl nl
  have em : term Z col.1 n hj = 0 := mesh_zero Z (ans.2 ⟨p,pa,pn⟩)
  rw [em]
  exact Mesh.nonneg _

variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
    (inj : Function.Injective ι) (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
    (nat : N₀.IsOmega (ι w)) {f' g' s' t' : N₀.Domain}
local_alias "tar" => kpair_interpretation_l N₀ (And.left Z') (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1
local_alias "im" => image_member_l ι inj all


variable {r' : N₀.Domain} (reg : Forest.Regular_d M D R B S z)
    (alg : Cba_d pairs B S z)

include hw alg reg inj all nat in
theoremₛ checked_majorant (pf : Charge_d tar (ι w) (ι B) (ι S) (ι z) f')
    (int : SectionIntegral_d tar (ι w) (ι B) (ι S) (ι z) f' (ι T) g')
    (hy : M.mem Y B) (neg : Imp_d pairs B S Y z N)
    (hr : UnitReal_d tar (ι w) r') (dt : Entry_d N₀ (ι d) t' g')
    (test : ∀ m, M.mem m w → ∀ k, M.mem k w → Entry_d N₀ (ι m) (ι k) r' →
      ∃ a U V W, M.mem a w ∧ DigitGap_d M a k ∧ M.mem U B ∧
      Imp_d pairs B S U z V ∧ Meet_d pairs B S Y V W ∧ ¬ ChargeHit_d N₀ f' (ι W) ∧
      MaskedBand_d M w T d m a U Y N) :
    ValueLE_d N₀ t' r' := by
  have ba' := (boolean_iff Z').mp (checked_boolean Z Z' ι inj all alg.toBoolean_d)
  refine band_majorant Z' nat ba' pf (checked_opens Z Z' ι inj all reg) int ((im).mpr hy)
    (Birth.checked_imp Z Z' ι inj all alg hy neg) hr dt ?_
  intro q
  obtain_dep ⟨n,rfl⟩ := move_onto Z Z' ι inj all hw nat q
  let m := move Z Z' ι inj all hw nat n
  obtain_dep ⟨k,hk,eq⟩ := (all _ _).mp (digit hr m).mem
  have mk : Entry_d N₀ (ι n.val) (ι k) r' := eq.symm ▸ digit_entry hr m
  obtain_dep ⟨a,U,V,W,ha,gap,hu,un,off,no,band⟩ := test _ n.mem _ hk mk
  let b : Mesh Z' nat := ⟨ι a,(im).mpr ha⟩
  refine ⟨b,ι U,ι V,ι W,?_,(im).mpr hu,Birth.checked_imp Z Z' ι inj all alg hu un,
    Birth.checked_meet Z Z' ι inj all off,no,checked_band Z Z' ι inj all band⟩
  apply inc Z'
  intro i hi
  obtain_dep ⟨v,hv,rfl⟩ := (all a _).mp hi
  apply (Mesh.succ (digit hr m) _).mpr
  rw [← eq]
  exact (gap.1 _ hv).imp (im).mpr (fun h => by rw [h]; exact fun _ => Iff.rfl)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
