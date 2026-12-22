import Formalizations.UniversalNull.CutGenerators
import Formalizations.UniversalNull.ChargeOrder

/-! A fixed digit gap on a mask with reversed integral inequality forces that mask to be zero. The amplifying mesh ranges over the internal naturals. -/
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
variable (tr : Trials_d pairs w J I H) (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (pf : Profile_d pairs w J f) (pg : Profile_d pairs w J g) (ph : Profile_d pairs w J h)
variable (alg : Cba_d pairs B S z) (pan : Panel_d pairs B S z J F)
local_alias "votes" => Samples.Vote_d M F
variable (pr : Probability_d pairs w B S z σ) (exh : Exhaustive_d pairs w B S z σ)
open Compression
variable (cost : ∀ x r s, ent x r σ → Limit_d pairs w H F x s → ValueEq_d M r s)
local_alias "restrictedTo" => fun f W => ∀ x r, ent x r W → CutMean_d pairs r x f H F J w

include hw tr ultra pf pg ph in
theoremₛ mean_gap_at (mr : Mean_d pairs w H f r) (ms : Mean_d pairs w H g s)
    (mt : Mean_d pairs w H h t) (n m : Mesh Z hw)
    (le : digit (mean_real Z hw tr pg ms) m ≤ digit (mean_real Z hw tr pf mr) m + 1)
    (bound : ∀ j, ∀ hj : M.mem j J,
      term Z pf m hj*n + term Z ph m hj ≤ term Z pg m hj*n + n) :
    digit (mean_real Z hw tr ph mt) m ≤ n+n+n+n+1 := by
  obtain_dep ⟨U,uh,l⟩ := mean_estimate Z hw tr pf ultra mr m
  obtain_dep ⟨V,vh,b⟩ := mean_estimate Z hw tr ph ultra mt m
  obtain_dep ⟨W,wh,q⟩ := mean_estimate Z hw tr pg ultra ms m
  obtain_dep ⟨L,lh,lu,lv⟩ := tr.2.1.2.2.2 U V uh vh
  obtain_dep ⟨D,di,dl,dw⟩ := common_trial ultra lh wh
  obtain_dep ⟨dj,fd,inh⟩ := tr.1 D di
  let d := size Z hw fd
  have pos : 0 < d := (size_pos (Z := Z) (hw := hw) fd).mpr inh
  have mid := sum_bound Z pf ph pg pg m n m 1 0 m n m 0 n dj fd (by
    intro j hj
    simpa only [mul_one,mul_zero,add_zero] using bound j hj)
  simp only [mul_one,mul_zero,add_zero] at mid
  have lower := (((l D (lu D dl) dj fd).scale n).add (b D (lv D dl) dj fd)).1
  let a := digit (mean_real Z hw tr pf mr) m
  let c := digit (mean_real Z hw tr ph mt) m
  have upper : total Z pg m dj fd ≤ (a+1)*d+d :=
    le_trans (q D dw dj fd).2 (add_le_add_left (mul_le_mul_of_nonneg_right
      le d.nonneg) _)
  apply le_of_mul_le_mul_right _ pos
  apply le_of_add_le_add_left (a := a*d*n)
  calc
    a*d*n + c*d ≤ total Z pf m dj fd*n + total Z ph m dj fd + (d*n+d) := lower
    _ ≤ total Z pg m dj fd*n + d*n + (d*n+d) := add_le_add_left mid _
    _ ≤ ((a+1)*d+d)*n + d*n + (d*n+d) :=
      add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_right upper n.nonneg) _) _
    _ = _ := by simp only [add_mul,one_mul,mul_comm n d]; ac_rfl

include hw tr ultra pf pg ph in
theoremₛ mean_gap_bound (mr : Mean_d pairs w H f r) (ms : Mean_d pairs w H g s)
    (mt : Mean_d pairs w H h t) (le : ValueLE_d M s r) (n m : Mesh Z hw)
    (bound : ∀ j, ∀ hj : M.mem j J,
      term Z pf m hj*n + term Z ph m hj ≤ term Z pg m hj*n + n) :
    digit (mean_real Z hw tr ph mt) m ≤ n+n+n+n+1 := by
  exact mean_gap_at Z hw tr ultra pf pg ph mr ms mt n m
    ((value_le (mean_real Z hw tr pg ms) (mean_real Z hw tr pf mr)).mp le m) bound

include hw tr ultra pf pg cost in
theoremₛ cut_gap_at (pr : Charge_d pairs w B S z σ) (xu : ent x u σ)
    (hr : UnitReal_d pairs w r) (hs : UnitReal_d pairs w s) (a : CutMean_d pairs r x f H F J w)
    (b : CutMean_d pairs s x g H F J w) (n m : Mesh Z hw)
    (le : digit hs m ≤ digit hr m + 1)
    (gap : ∀ j, ∀ hj : M.mem j J, votes x j → term Z pf n hj + 1 < term Z pg n hj) :
    digit (pr.2.1 _ _ xu).1 m ≤ n+n+n+n+1+1 := by
  obtain_dep ⟨h,t,ph,mt,eq,yes,no⟩ := charge_indicator Z hw tr ultra cost pr xu
  obtain_dep ⟨f',af,mr⟩ := a
  obtain_dep ⟨g',ag,ms⟩ := b
  apply le_trans ((value_le (pr.2.1 _ _ xu).1 (mean_real Z hw tr ph mt)).mp eq.1 m)
  refine add_le_add_left (mean_gap_at Z hw tr ultra af.1 ag.1 ph mr ms mt n m le ?_) _
  intro j hj
  by_cases v : votes x j
  · rw [accepted_term Z hw pf af hj v,accepted_term Z hw pg ag hj v,yes _ hj v]
    calc
      _ ≤ (term Z pf n hj+1)*m + m := add_le_add_left (coherent (voter_real Z pf hj) m n) _
      _ = (term Z pf n hj+1+1)*m := by rw [add_mul (_+1),one_mul]
      _ ≤ term Z pg n hj*m := mul_le_mul_of_nonneg_right (Mesh.step.mp (gap j hj v)) m.nonneg
      _ ≤ (term Z pg m hj + 1)*n := coherent (voter_real Z pg hj) n m
      _ = _ := by rw [add_mul,one_mul]
  rw [rejected_term Z hw af hj v,no _ hj v,zero_mul,add_zero]
  exact Mesh.nonneg _

include hw tr ultra pf pg pr cost in
theoremₛ cut_separation (hx : M.mem x B) (a : CutMean_d pairs r x f H F J w)
    (b : CutMean_d pairs s x g H F J w) (le : ValueLE_d M s r) (n : Mesh Z hw)
    (gap : ∀ j, ∀ hj : M.mem j J, votes x j → term Z pf n hj + 1 < term Z pg n hj) :
    x = z := by
  obtain_dep ⟨u,_,xu⟩ := pr.1.choose_spec.2.2.2 _ hx
  have hr := mean_real Z hw tr a.choose_spec.1.1 a.choose_spec.2
  have hs := mean_real Z hw tr b.choose_spec.1.1 b.choose_spec.2
  exact charge_zero Z hw pr xu (n+n+n+n+1+1) (fun m =>
    cut_gap_at Z hw tr ultra pf pg cost (charge_of_price Z pr) xu hr hs a b n m
      ((value_le hs hr).mp le m) gap)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
