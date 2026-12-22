import Formalizations.UniversalNull.PanelOver
import Formalizations.UniversalNull.DenseState
import Formalizations.UniversalNull.ChargeTrials

/-! Obtain weak states as limits of ultrafilter votes, with every voter avoiding the entire null ideal. -/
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
open Forest Insertion Samples
open Samples.Pricing Samples.Disintegration Birth Samples.Average Samples.Mesh
variable (alg : BooleanZF.Boolean_d pairs A R z) (big : BooleanZF.Boolean_d pairs B S o)
    (inc : Inclusion_d pairs A R z B S o h) (ch : Charge_d pairs w A R z f)
    (base : Base_d M B S o D)
    (compat : ∀ x y, ent x y h → ChargeHit_d M f x → ∀ d, M.mem d D →
      ∀ m, BooleanZF.Meet_d pairs B S y d m → m ≠ o)
    (pan : Panel_d pairs A R z J F)
    (good : ∀ j, M.mem j J → ∀ x, Vote_d M F x j → ChargeHit_d M f x)

include hw alg pan in
theoremₛ panel_charge (tr : Trials_d pairs w J I H) (ultra : FilterZF.Maximal_d (ℳ := M) I H) :
    ∃ f, Charge_d pairs w A R z f ∧
      (∀ x r, ent x r f → Limit_d pairs w H F x r) ∧
      ∀ x r, ent x r f → (∀ j, M.mem j J → Vote_d M F x j) →
        ∀ n k, ent n k r → k = n := by
  obtain_dep ⟨P,f,sp,ff,lim⟩ := limits_exist Z hw ultra A F
  refine ⟨f,⟨⟨P,sp,ff⟩,?_,?_⟩,lim,?_⟩
  · intro x r xr
    have hx := ff.input_mem_of_pairMember xr
    have v := lim _ _ xr
    refine ⟨real_limit Z hw tr ultra v,?_,?_⟩
    · intro eq n k nk
      subst x
      exact null_limit Z tr pan ultra v nk
    exact fun top _ _ nk => full_limit Z hw tr pan ultra hx top v nk
  · intro x y c r s t xr ys ct disj join
    exact sum_limit Z hw ((boolean_iff Z).mpr alg).1 tr pan ultra (ff.input_mem_of_pairMember xr)
      (ff.input_mem_of_pairMember ys) disj join (lim x r xr) (lim y s ys) (lim c t ct)
  intro x r xr all
  obtain_dep ⟨a,t⟩ := alg.imp _ _ alg.bot_mem alg.bot_mem
  have high y (hy : M.mem y A) := (t.2 _ hy).mpr
    (fun _ m => (BooleanZF.meet_bounds_d pairs alg.order m).2)
  obtain_dep ⟨s,_,as'⟩ := ff.2.2 _ t.1
  have eq := same_limit Z hw tr ultra (lim x r xr) (lim a s as') (by
    intro j hj
    refine ⟨fun _ => ?_,fun _ => all _ hj⟩
    obtain_dep ⟨_,_,fg,states⟩ := pan
    obtain_dep ⟨U,_,ju⟩ := fg.2.2 _ hj
    obtain_dep ⟨p,hp⟩ := (states _ _ ju).1.2.2.1
    exact ⟨U,ju,(states _ _ ju).2.1 p hp a t.1 (high p ((states _ _ ju).1.1 p hp))⟩)
  subst s
  exact fun _ _ nk => full_limit Z hw tr pan ultra t.1 high (lim _ _ as') nk

include hw alg ch in
theoremₛ votes_for_charge : ∃ J I H F, Trials_d pairs w J I H ∧ Panel_d pairs A R z J F ∧
    (∀ j, M.mem j J → ∀ x, Vote_d M F x j → ChargeHit_d M f x) ∧
    FilterZF.Maximal_d (ℳ := M) I H ∧
    ∀ x r s, ent x r f → Limit_d pairs w H F x s → ValueEq_d M r s := by
  obtainₛ T,one := ⟪{f}⟫
  obtainₛ Q,cut := ⟪x ∈ A | ∃ r, entry_sat_l(x,r,f) ∧ nonzeroValue_sat_l(r)⟫
  have spec x : M.mem x Q ↔ ChargeHit_d M f x := by
    obtain_dep ⟨_,_,ff⟩ := ch.1
    exact (cut _).trans ⟨And.right,fun ⟨r,xr,pos⟩ => ⟨ff.input_mem_of_pairMember xr,r,xr,pos⟩⟩
  have small : card T w := by
    obtain_dep ⟨a,_,ha⟩ := hw.1.1
    obtainₛ i,fi,read := ⟪t ∈ T ↦ y ∈ w | y = a⟫ using pairs
    exact ⟨i,fi,fun _ _ _ x y => ((one _).mp (fi.input_mem_of_pairMember x)).trans
      ((one _).mp (fi.input_mem_of_pairMember y)).symm⟩
  have det : Detecting_d pairs w A R z Q T := by
    refine ⟨⟨f,(one _).mpr rfl⟩,small,fun _ h => ((one _).mp h).symm ▸ ch,?_⟩
    intro x
    refine (spec x).trans ⟨fun h => ⟨f,(one _).mpr rfl,h⟩,?_⟩
    rintro ⟨s,hs,k⟩
    exact (one _).mp hs ▸ k
  obtain_dep ⟨U,locus⟩ := detecting_locus Z hw alg det
  obtain_dep ⟨J,I,H,F,tr,pan,yes,u,lim⟩ := tested_panel Z hw alg locus ch
    (fun x _ xr pos => (spec x).mpr ⟨_,xr,pos⟩)
  exact ⟨J,I,H,F,tr,pan,fun j hj x h => (spec x).mp (yes j hj x h),u,lim⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
