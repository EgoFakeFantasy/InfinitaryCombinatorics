import Formalizations.UniversalNull.SlopeTotal
import Formalizations.UniversalNull.GridProduct
import Formalizations.UniversalNull.MeanIndicator

/-! For each internal mesh the digit error and the uncovered part cost at most four units in total. Rescaling in the model gives equality of the re-integrated value with the original joint mass. -/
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
open Forest Insertion
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
open Samples Samples.Pricing
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D V D
local_alias "ezD" => preserves_zfc_l od Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)
open Samples.Disintegration Samples.Average Birth Samples.Mesh
variable {Γ H' A' B' U' T' K' : M.Domain}
variable (reg : Regular_d M D V B S z)
    (alg : BooleanZF.Cba_d pairs B S z) (big : BooleanZF.Cba_d pairs A R o)
    (emb : BooleanZF.Cbh_d pairs B S z A R o L)
    (mono : ∀ Y W y, ent Y y L → ent W y L → Y = W)
    (pg : Probability_d pairs w B S z g)
    (exh : Exhaustive_d pairs w B S z g) (ch : Charge_d pairs w A R o f)
    (margin : ∀ Y y r s, ent Y y L → ent Y r g → ent y s f → ValueEq_d M r s)
    (pan : Panel_d pairs A R o J F) (tr : Trials_d pairs w J I H)
    (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (exhaust : Exhaust_d pairs w B S z L H F)
    (live : ∀ Y y, Y ≠ z → ent Y y L → ∃ n, M.mem n w ∧ Frequent_d pairs H F n y)
    (source : ∀ x, ChargeHit_d M f x → ∃ n, M.mem n w ∧ Frequent_d pairs H F n x)
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (good : ∀ j, M.mem j J → ∀ x, Samples.Vote_d M F x j → ChargeHit_d M f x)
    (factors : ∀ x r, M.mem x A → Factor_d pairs w B z L A R f x r → Balanced_d pairs w B z L H F x r)
variable (prof : Profile_d pairs w J h)
    (tab : Table_d M w A B T) (digits : StateDigits Z od b t w A T)
    (col : Column_d pairs w J G T x h)
    (pg' : Panel_d pairs B S z J G)
    (lift : ∀ j, M.mem j J → ∀ Y y, ent Y y L →
      (Samples.Vote_d M G Y j ↔ Samples.Vote_d M F y j))
variable (nt : NamedCharge_d M w D V b A R o t)
    (view : FilteredView Z od b w B L A R o J F H t)

include hw tr ultra prof in
theoremₛ total_to_mean (mr : Mean_d pairs w H h r) (lim : Samples.Limit_d pairs w H F x s)
    (est : ∀ n : Mesh Z hw, ∃ K, M.mem K H ∧ ∀ D, M.mem D K → ∀ (dj : M.MemberSubset D J) (fd : fin D),
      Near (Average.total Z prof n dj fd) (votes Z hw F x fd * n) (size Z hw fd + size Z hw fd)) :
    ValueEq_d M r s := by
  have hs := real_limit Z hw tr ultra lim
  apply from_near (mean_real Z hw tr prof mr) hs (1+(1+1)+1 : Mesh Z hw)
  intro n
  obtain_dep ⟨U,uh,first⟩ := mean_estimate Z hw tr prof ultra mr n
  obtain_dep ⟨V,vh,second⟩ := lim.2 _ _ (digit_entry hs n)
  obtain_dep ⟨K,kh,bound⟩ := est n
  obtain_dep ⟨W,wh,wu,wv⟩ := tr.2.1.2.2.2 _ _ uh vh
  obtain_dep ⟨D,di,dw,dk⟩ := common_trial ultra wh kh
  obtain_dep ⟨dj,fd,inh⟩ := tr.1 _ di
  obtain_dep ⟨X,sx,cell⟩ := second D (wv _ dw)
  have b := ((within_iff n (digit hs n) fd (slice_fin Z fd sx) (slice_sub sx)).mp
    (within Z hw n.mem cell)).2
  have mid := bound D dk dj fd
  rw [votes_eq Z hw fd sx] at mid
  have near := ((first D (wu _ dw) dj fd).trans mid).trans (cell_close b)
  apply Near.cancel _ ((size_pos (Z := Z) (hw := hw) fd).mpr inh)
  simpa only [add_mul,one_mul] using near

include hw od hb reg alg big emb mono pan tr ultra exhaust onto tab digits col pg' lift view in
theoremₛ recover_mean (hx : M.mem x A) (mr : Mean_d pairs w H h r)
    (lim : Samples.Limit_d pairs w H F x s) : ValueEq_d M r s := by
  obtain_dep ⟨W,neg⟩ := alg.imp _ _ alg.bot_mem alg.bot_mem
  obtain_dep ⟨u,_,wu⟩ := emb.function.2.2 _ neg.1
  have high := emb.neg _ _ _ _ emb.zero wu neg
  have full j (hj : M.mem j J) : Samples.Vote_d M F u j := by
    have panel := pan
    obtain_dep ⟨_,_,ff,st⟩ := panel
    obtain_dep ⟨U,_,ju⟩ := ff.2.2 _ hj
    exact ⟨U,ju,((st _ _ ju).2.2.2 _ big.bot_mem _ high).mpr (st _ _ ju).1.2.1⟩
  have nz : W ≠ z := by
    intro eq
    have db := (reg.1 _).mpr (full_open Z D V)
    have dw := (neg.2 _ db).mpr (fun _ m => (BooleanZF.meet_bounds_d pairs alg.order m).2)
    exact reg.2.1 _ (eq ▸ ((reg.2.2 _ _).mp dw).2.2 b hb)
  apply total_to_mean Z hw tr ultra col.1 mr lim
  intro n
  obtain_dep ⟨X,Y,a,d,xa,yd,dis,join,sl,small⟩ :=
    slope_exhaust Z hw od reg alg big emb mono pan tr ultra exhaust enum onto tab digits col pg'
      lift view hx n neg.1 nz
  exact slope_total Z hw alg big emb pan tr ultra col.1 n xa yd wu dis join full sl small

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
