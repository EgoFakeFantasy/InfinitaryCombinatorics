import Formalizations.UniversalNull.QuotedIntegral
import Formalizations.UniversalNull.WeakConditioning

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
variable (base : Charge_d pairs w B S z g) (can : CanQuote Z D V b w B A R o L Q od)

include hw od reg alg emb onto base in
theoremₛ charge_quotes_from_table (tab : Table_d M w A B T)
    (read : QuotedReadings Z D V w B A R o L Q T) :
    ∃ f, Charge_d pairs w A R o f ∧
      (∀ Y y r s, ent Y y L → ent Y r g → ent y s f → ValueEq_d M r s) ∧
      (∀ Y y d r s t, ent Y y L → Quote_d M Q Y d r → UnitReal_d pairs w r →
        ent y s f → ent d t f → ProductValue_d pairs w r s t) ∧
      ∃ J I H F,
        Panel_d pairs B S z J F ∧ Trials_d pairs w J I H ∧ FilterZF.Maximal_d (ℳ := M) I H ∧
        (∀ Y r s, ent Y r g → Samples.Limit_d pairs w H F Y s → ValueEq_d M r s) ∧
        ∀ x r, ent x r f → ∃ h, Column_d pairs w J F T x h ∧ Mean_d pairs w H h r := by
  have real : Realizations Z D V w A R o L T := by
    intro Ω gs
    obtain_dep ⟨zz,e,Γ,v,inj,full,trace,law,hit⟩ := read Ω gs
    exact ⟨zz,e,Γ,v,inj,full,trace,law.1,hit⟩
  obtain_dep ⟨J,I,H,F,tr,pan,_,uf,eq⟩ := votes_for_charge Z hw alg.toBoolean_d base
  obtain_dep ⟨_,p,_,fp,lim⟩ := limits_exist Z hw uf B F
  obtain_dep ⟨f,cf,cols⟩ := table_charge Z enum onto od hw reg alg tab real pan tr uf
  refine ⟨f,cf,?_,?_,J,I,H,F,pan,tr,uf,eq,cols⟩
  · intro Y y r s yy yr ys
    have yb := emb.function.input_mem_of_pairMember yy
    obtain_dep ⟨d,_,yd⟩ := fp.2.2 _ yb
    obtain_dep ⟨u,col,ms⟩ := cols _ _ ys
    have rd := eq _ _ _ yr (lim _ _ yd)
    have sd := price_indicator Z enum onto od hw reg alg (emb.function.output_mem_of_pairMember yy)
      real pan tr uf col ms yb yy (lim _ _ yd)
    have hr := (base.2.1 _ _ yr).1
    have hd := real_limit Z hw tr uf (lim _ _ yd)
    have hs := (cf.2.1 _ _ ys).1
    exact ⟨value_trans Z hr hd hs rd.1 sd.2 hw,value_trans Z hs hd hr sd.1 rd.2 hw⟩
  intro Y y d r s t yy q hr ys dt
  obtain_dep ⟨u,cy,ms⟩ := cols _ _ ys
  obtain_dep ⟨v,cd,mt⟩ := cols _ _ dt
  obtain_dep ⟨_,_,ff⟩ := cf.1
  exact price_times Z enum onto od hw reg read pan tr uf cy cd ms mt
    (ff.input_mem_of_pairMember ys) (ff.input_mem_of_pairMember dt) yy q hr

include hw od hb top reg alg emb onto base can in
theoremₛ charge_quotes :
    ∃ f, Charge_d pairs w A R o f ∧
      (∀ Y y r s, ent Y y L → ent Y r g → ent y s f → ValueEq_d M r s) ∧
      (∀ Y y d r s t, ent Y y L → Quote_d M Q Y d r → UnitReal_d pairs w r →
        ent y s f → ent d t f → ProductValue_d pairs w r s t) ∧
      ∃ T J I H F, Table_d M w A B T ∧ QuotedReadings Z D V w B A R o L Q T ∧
        Panel_d pairs B S z J F ∧ Trials_d pairs w J I H ∧ FilterZF.Maximal_d (ℳ := M) I H ∧
        (∀ Y r s, ent Y r g → Samples.Limit_d pairs w H F Y s → ValueEq_d M r s) ∧
        ∀ x r, ent x r f → ∃ h, Column_d pairs w J F T x h ∧ Mean_d pairs w H h r := by
  obtain_dep ⟨T,tab,read⟩ := quoted_table Z od hb top reg can
  obtain_dep ⟨f,cf,first,price,J,I,H,F,pan,tr,uf,eq,cols⟩ :=
    charge_quotes_from_table Z hw od reg alg emb enum onto base tab read
  exact ⟨f,cf,first,price,T,J,I,H,F,tab,read,pan,tr,uf,eq,cols⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
