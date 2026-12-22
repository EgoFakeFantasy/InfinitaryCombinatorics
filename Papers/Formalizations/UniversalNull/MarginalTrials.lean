import Formalizations.UniversalNull.WeakLimit
import Formalizations.UniversalNull.StateDisintegration
import Formalizations.UniversalNull.ForceChargeHit
import Formalizations.UniversalNull.CheckedBoolean

/-! Use an exhaustive strictly positive marginal to condition a joint charge. Positive mass is required only on the base, allowing kernels on the other side. -/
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

include hw big emb pg exh ch margin in
theoremₛ full_marginal_trials :
    ∃ J I H F, Panel_d pairs A R o J F ∧ Trials_d pairs w J I H ∧
      FilterZF.Maximal_d (ℳ := M) I H ∧ Exhaust_d pairs w B S z L H F ∧
      (∀ Y y, Y ≠ z → ent Y y L → ∃ n, M.mem n w ∧ Frequent_d pairs H F n y) ∧
      (∀ x, ChargeHit_d M f x → ∃ n, M.mem n w ∧ Frequent_d pairs H F n x) ∧
      (∀ x r, M.mem x A → Factor_d pairs w B z L A R f x r → Balanced_d pairs w B z L H F x r) ∧
      (∀ j, M.mem j J → ∀ x, Vote_d M F x j → ChargeHit_d M f x) ∧
      ∀ x r s, ent x r f → Limit_d pairs w H F x s → ValueEq_d M r s := by
  obtain_dep ⟨J,I,H,F,tr,pan,good,ultra,agree⟩ := votes_for_charge Z hw big.toBoolean_d ch
  obtain_dep ⟨h,ph,lim,_⟩ := panel_charge Z hw big.toBoolean_d pan tr ultra
  obtain_dep ⟨_,_,fg⟩ := pg.1
  obtain_dep ⟨_,_,ff⟩ := ch.1
  obtain_dep ⟨_,_,fh⟩ := ph.1
  have poss x (hit : ChargeHit_d M f x) : ∃ n, M.mem n w ∧ Frequent_d pairs H F n x := by
    obtain_dep ⟨r,xr,nz⟩ := hit
    obtain_dep ⟨s,_,xs⟩ := fh.2.2 _ (ff.input_mem_of_pairMember xr)
    exact nonzero_freq Z (lim _ _ xs) (le_positive Z hw (ch.2.1 _ _ xr).1
      (ph.2.1 _ _ xs).1 (agree _ _ _ xr (lim _ _ xs)).1 nz)
  have base Y y s (nz : Y ≠ z) (yy : ent Y y L) (ys : ent y s f) : NonzeroValue_d M s := by
    obtain_dep ⟨r,_,yr⟩ := fg.2.2 _ (emb.function.input_mem_of_pairMember yy)
    exact le_positive Z hw (pg.2.1 _ _ yr).1 (ch.2.1 _ _ ys).1 (margin _ _ _ _ yy yr ys).1
      ((pg.2.1 _ _ yr).2.2.2 nz)
  refine ⟨J,I,H,F,pan,tr,ultra,?_,?_,poss,?_,good,agree⟩
  · apply exhaust_of_restriction Z hw pg exh emb tr ultra
    intro Y y r yy yr
    have ya := emb.function.output_mem_of_pairMember yy
    obtain_dep ⟨s,_,ys⟩ := ff.2.2 _ ya
    obtain_dep ⟨t,_,yt⟩ := fh.2.2 _ ya
    exact ⟨t,(ph.2.1 _ _ yt).1,lim _ _ yt,
      value_trans Z (ph.2.1 _ _ yt).1 (ch.2.1 _ _ ys).1 (pg.2.1 _ _ yr).1
        (agree _ _ _ ys (lim _ _ yt)).2 (margin _ _ _ _ yy yr ys).2 hw⟩
  · intro Y y nz yy
    obtain_dep ⟨s,_,ys⟩ := ff.2.2 _ (emb.function.output_mem_of_pairMember yy)
    exact poss y ⟨s,ys,base _ _ _ nz yy ys⟩
  intro x r hx fact
  refine balanced_on_base Z hw big emb pan tr (f := h) (fun a ha => by
    obtain_dep ⟨s,_,as'⟩ := fh.2.2 _ ha
    exact ⟨s,as'⟩) (fun _ _ ys => (ph.2.1 _ _ ys).1) ?_ lim hx ?_
  · intro Y y s nz yy ys
    obtain_dep ⟨i,_,yi⟩ := ff.2.2 _ (emb.function.output_mem_of_pairMember yy)
    exact le_positive Z hw (ch.2.1 _ _ yi).1 (ph.2.1 _ _ ys).1
      (agree _ _ _ yi (lim _ _ ys)).1 (base _ _ _ nz yy yi)
  refine ⟨fact.1,?_⟩
  intro Y yb nz y d s t yy md ys dt
  obtain_dep ⟨i,_,yi⟩ := ff.2.2 _ (emb.function.output_mem_of_pairMember yy)
  obtain_dep ⟨j,_,dj⟩ := ff.2.2 _ md.1
  have hr := fact.1
  exact product_congr (Z := Z) hr (ch.2.1 _ _ yi).1 (ch.2.1 _ _ dj).1
    hr (ph.2.1 _ _ ys).1 (ph.2.1 _ _ dt).1 hw
    (from_near hr hr (0 : Mesh Z hw) fun _ => Near.refl _) (agree _ _ _ yi (lim _ _ ys))
    (agree _ _ _ dj (lim _ _ dt)) (fact.2 _ yb nz _ _ _ _ yy md yi dj)

include hw big emb pg exh ch margin in
theoremₛ marginal_trials :
    ∃ J I H F, Panel_d pairs A R o J F ∧ Trials_d pairs w J I H ∧
      FilterZF.Maximal_d (ℳ := M) I H ∧ Exhaust_d pairs w B S z L H F ∧
      (∀ Y y, Y ≠ z → ent Y y L → ∃ n, M.mem n w ∧ Frequent_d pairs H F n y) ∧
      (∀ x, ChargeHit_d M f x → ∃ n, M.mem n w ∧ Frequent_d pairs H F n x) ∧
      (∀ x r, M.mem x A → Factor_d pairs w B z L A R f x r → Balanced_d pairs w B z L H F x r) ∧
      ∀ j, M.mem j J → ∀ x, Vote_d M F x j → ChargeHit_d M f x := by
  obtain_dep ⟨J,I,H,F,panel,trial,uf,ex,base,poss,bal,good,_⟩ :=
    full_marginal_trials Z hw big emb pg exh ch margin
  exact ⟨J,I,H,F,panel,trial,uf,ex,base,poss,bal,good⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
