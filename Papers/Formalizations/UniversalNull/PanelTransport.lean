import Formalizations.UniversalNull.SectionTower
import Formalizations.UniversalNull.ContinuousPull
import Formalizations.UniversalNull.PullIntegral

/-! Transport a single fixed panel through restriction and conditional integration. No strict positivity of the outer marginal is assumed. -/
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
variable (alg : Cba_d pairs B S z) (tab : Pricing.Table_d M w A B T)
    (hx : M.mem x A) (n : Mesh Z hw)

open Forest Insertion Samples.Disintegration
variable (ord : Cond_order_d M D R D) (reg : Forest.Regular_d M D R B S z)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b R)

    (ba : Cba_d pairs A E o)
    (nt : NamedCharge_d M w D R b A E o t)
    (nu : NamedCharge_d M w D R b A E o u)
local_alias "atD" => extension_l M zf D R D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D R D
local_alias "ezD" => preserves_zfc_l ord Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D R D Ω s (e x)
open Samples.Pricing
open Samples.Disintegration RandomInput
variable (pan : Panel_d pairs B S z J F) (tr : Trials_d pairs w J I H)
    (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (truth : TruthDigits_d M w D R b t A B T)
    (price : Charge_d pairs w A E o σ)
    (mix : ∀ v r, ent v r σ → ∃ q s, Column_d pairs w J F T v q ∧
      Mean_d pairs w H q s ∧ ValueEq_d M r s)
    (nc : NamedCharge_d M w D R b C L c v)
    (res : Charge_d pairs w C L c φ)
    (adj : NamedCompositeView Z (D := D) (V := R) b t h v)
    (hom : Bh_d pairs C L c A E o h)
    (view : SectionView Z ord w b A E o X t v)
    (sect : SectionIntegral_d pairs w A E o σ X φ)
    (allCuts : ∀ y, M.mem y C → ∀ n, M.mem n w → ∃ V, DigitCuts_d pairs w A E o X y n V)

include hw ord reg onto hb top nt nc price mix alg pan tr ultra res truth hom adj in
theoremₛ panel_restrict (margin : Marginal_d M h φ σ) :
    ∃ Q, TruthDigits_d M w D R b v C B Q ∧ ∀ y r, ent y r φ →
      ∃ q s, Column_d pairs w J F Q y q ∧ Mean_d pairs w H q s ∧ ValueEq_d M r s := by
  obtain_dep ⟨Q,tab,digits⟩ := state_digits Z ord hb top reg nc
  have out := force_digits Z ord hb top enum onto tab digits nc
  have real := state_realizations Z ord hb top reg nc digits
  obtain_dep ⟨q,pq,cols⟩ := table_charge Z enum onto ord hw reg alg tab real pan tr ultra
  refine ⟨Q,out,?_⟩
  intro y r yr
  have hy := res.1.choose_spec.2.input_mem_of_pairMember yr
  obtain_dep ⟨s,_,ys⟩ := pq.1.choose_spec.2.2.2 _ hy
  obtain_dep ⟨a,col,ms⟩ := cols _ _ ys
  obtain_dep ⟨x,hx,yx⟩ := hom.function.2.2 _ hy
  obtain_dep ⟨d,_,xd⟩ := price.1.choose_spec.2.2.2 _ hx
  obtain_dep ⟨p,l,read,ml,dl⟩ := mix x d xd
  have marks := pulled_marks Z ord hb top reg hom nt nc enum onto adj out truth yx
  have eq := agrees_mean Z hw reg marks pan tr ultra col read ms ml
  have hr := (res.2.1 _ _ yr).1
  have hd := (price.2.1 _ _ xd).1
  have hl := mean_real Z hw tr read.1 ml
  exact ⟨a,s,col,ms,eq_chain Z hw hr hl (pq.2.1 _ _ ys).1
    (eq_chain Z hw hr hd hl (margin _ _ _ _ yx yr xd) dl) ⟨eq.2,eq.1⟩⟩

include hw ord reg onto hb top nt nc price mix alg pan tr ultra res truth view sect allCuts in
theoremₛ panel_tower :
    ∃ Q, TruthDigits_d M w D R b v C B Q ∧ ∀ y r, ent y r φ →
      ∃ q s, Column_d pairs w J F Q y q ∧ Mean_d pairs w H q s ∧ ValueEq_d M r s := by
  obtain_dep ⟨Q,tab,digits⟩ := state_digits Z ord hb top reg nc
  have out := force_digits Z ord hb top enum onto tab digits nc
  have real := state_realizations Z ord hb top reg nc digits
  obtain_dep ⟨q,pq,cols⟩ := table_charge Z enum onto ord hw reg alg tab real pan tr ultra
  refine ⟨Q,out,?_⟩
  intro y r yr
  have hy := res.1.choose_spec.2.input_mem_of_pairMember yr
  obtain_dep ⟨s,_,ys⟩ := pq.1.choose_spec.2.2.2 _ hy
  obtain_dep ⟨a,col,ms⟩ := cols _ _ ys
  have step := section_conditional Z hw ord hb top nt nc out hy view
  have eq := conditional_identity Z hw ord reg enum onto hb top truth nt pan mix step tr ultra
    price (allCuts _ hy) (section_expected Z hw sect yr) col ms
  exact ⟨a,s,col,ms,eq.2,eq.1⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
