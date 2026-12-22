import Formalizations.UniversalNull.RecoverMean
import Formalizations.UniversalNull.ProjectPanel
import Formalizations.UniversalNull.TruthDigits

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
variable (agree : ∀ x r s, ent x r f → Samples.Limit_d pairs w H F x s → ValueEq_d M r s)

include hw alg emb pg ch margin tr ultra pg' lift agree in
theoremₛ project_representation :
    ∃ h, Samples.Represents_d pairs w B S z g J I H G h := by
  obtain_dep ⟨P,h,pw,fh,lim⟩ := limits_exist Z hw ultra B G
  obtain_dep ⟨_,u,_,fu,lim'⟩ := limits_exist Z hw ultra A F
  obtain_dep ⟨_,_,ff⟩ := ch.1
  have eq Y r s (yr : ent Y r g) (ys : ent Y s h) : ValueEq_d M r s := by
    obtain_dep ⟨y,hy,yy⟩ := emb.function.2.2 _ (fh.input_mem_of_pairMember ys)
    obtain_dep ⟨q,_,yq⟩ := ff.2.2 _ hy
    obtain_dep ⟨a,_,ya⟩ := fu.2.2 _ hy
    obtain rfl := same_limit Z hw tr ultra (lim _ _ ys) (lim' _ _ ya)
      (fun j hj => lift _ hj _ _ yy)
    have v := margin _ _ _ _ yy yr yq
    have w' := agree _ _ _ yq (lim' _ _ ya)
    have hr := (pg.2.1 _ _ yr).1
    have hq := (ch.2.1 _ _ yq).1
    have hs := real_limit Z hw tr ultra (lim _ _ ys)
    exact ⟨value_trans Z hr hq hs v.1 w'.1 hw,value_trans Z hs hq hr w'.2 v.2 hw⟩
  have pos : Samples.Positive_d pairs w B z H G := by
    intro Y yb nz
    obtain_dep ⟨_,_,fg⟩ := pg.1
    obtain_dep ⟨r,_,yr⟩ := fg.2.2 _ yb
    obtain_dep ⟨s,_,ys⟩ := fh.2.2 _ yb
    exact nonzero_freq Z (lim _ _ ys) (le_positive Z hw (pg.2.1 _ _ yr).1
      (real_limit Z hw tr ultra (lim _ _ ys)) (eq _ _ _ yr ys).1 ((pg.2.1 _ _ yr).2.2.2 nz))
  exact ⟨h,pg',tr,ultra,pos,
    from_limits Z hw (finitary Z alg) pg' tr pos ultra (fun _ h => h) pw fh lim,lim,eq⟩

include hw od hb top reg alg big emb mono pan tr ultra exhaust onto tab digits pg' lift nt view ch agree in
theoremₛ integrated_conditionals :
    ∃ u, Charge_d pairs w A R o u ∧ (∀ x r, ent x r u →
      ∃ h, Column_d pairs w J G T x h ∧ Mean_d pairs w H h r) ∧
      ∀ x r s, ent x r f → ent x s u → ValueEq_d M r s := by
  have real := state_realizations Z od hb top reg nt digits
  obtain_dep ⟨u,cu,cols⟩ := table_charge Z enum onto od hw reg alg tab real pg' tr ultra
  refine ⟨u,cu,cols,?_⟩
  intro x r s xr xs
  obtain_dep ⟨_,_,ff⟩ := ch.1
  have hx := ff.input_mem_of_pairMember xr
  obtain_dep ⟨_,p,_,fp,lim⟩ := limits_exist Z hw ultra A F
  obtain_dep ⟨v,_,xv⟩ := fp.2.2 _ hx
  obtain_dep ⟨h,col,mr⟩ := cols _ _ xs
  have a := recover_mean Z hw od hb reg alg big emb mono pan tr ultra exhaust enum onto
    tab digits col pg' lift view hx mr (lim _ _ xv)
  have b := agree _ _ _ xr (lim _ _ xv)
  have hr := (ch.2.1 _ _ xr).1
  have hs := (cu.2.1 _ _ xs).1
  have hv := real_limit Z hw tr ultra (lim _ _ xv)
  exact ⟨value_trans Z hr hv hs b.1 a.2 hw,value_trans Z hs hv hr a.1 b.2 hw⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
