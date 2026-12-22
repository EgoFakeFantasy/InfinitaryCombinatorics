import Formalizations.UniversalNull.IteratedValue
import Formalizations.UniversalNull.ForceCharge

/-! When the outer charge is defined by section integration in the generic extension, every one of its truth tables reads that conditional value. -/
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
    (st : State_d pairs B S z U)
    (fv : fn V n.val A) (pg : Profile_d pairs w n.val g)
    (read : ∀ i, M.mem i n.val → ∀ v r, ent i v V → ent i r g → Reading_d pairs w T U v r)
    (truth : TruthDigits_d M w D R b t A B T)
    (nt : NamedCharge_d M w D R b A E o t)
local_alias "atD" => extension_l M zf D R D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D R D
local_alias "ezD" => preserves_zfc_l ord Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D R D Ω s (e x)
variable (cuts : DigitCuts_d pairs w A E o X x n.val V)
    (pan : Panel_d pairs B S z J F)
    (paid : Profile_d pairs w n.val h)
    (co : ∀ i r, ent i r h ↔ ∃ v, ent i v V ∧ ent v r σ)
    (mix : ∀ v r, ent v r σ → ∃ q s, Column_d pairs w J F T v q ∧
      Mean_d pairs w H q s ∧ ValueEq_d M r s)
variable (integral : ConditionalValue Z ord b t w A E o X x Q y)
    (tr : Trials_d pairs w J I H) (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (price : Charge_d pairs w A E o σ)
    (avail : ∀ n, M.mem n w → ∃ V, DigitCuts_d pairs w A E o X x n V)
    (direct : Expected_d pairs w A E o σ X x s)
variable (nu : NamedCharge_d M w D R b C L c u)
    (out : TruthDigits_d M w D R b u C B Q)
    (hy : M.mem y C)

def SectionView (w b A E o X t u : M.Domain) : Prop :=
  ∀ Γ, ∀ gs : Generic_d M D R D Γ, ∀ e : M.Domain → (atD Γ).Domain, chkD Γ e →
    Function.Injective e → (∀ x y, (atD Γ).mem y (e x) ↔ ∃ p, M.mem p x ∧ e p = y) →
    ∀ a f, valD Γ t a → valD Γ u f →
      SectionIntegral_d (interp (ezD gs)) (e w) (e A) (e E) (e o) a (e X) f

include hw hb top nt nu out hy in
theoremₛ section_conditional (view : SectionView Z ord w b A E o X t u) :
    ConditionalValue Z ord b t w A E o X y Q y := by
  intro Γ gs
  obtain_dep ⟨p,gp⟩ := gs.inhabited
  have gb := gs.upward _ _ gp hb (top _ (gs.proper _ gp).1)
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l ord zf gs gb
  obtain_dep ⟨a,va⟩ := name_value_l (R := R) (z := D) (U := Γ) nt.1
  obtain_dep ⟨f,vf⟩ := name_value_l (R := R) (z := D) (U := Γ) nu.1
  have ch := read_charge Z ord gs hb top e chk nu vf
  obtain_dep ⟨s,_,ys⟩ := ch.1.choose_spec.2.2.2 _ ((image_member_l e inj full).mpr hy)
  have nat := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l (ezD gs))) hw
  refine ⟨e,a,s,chk,inj,full,va,
    section_expected (ezD gs) nat (view Γ gs e chk inj full a f va vf) ys,?_⟩
  intro n hn k hk Y mark hit
  obtain_dep ⟨r,yr,nk⟩ := (read_true_digit Z ord gs hb top out e chk inj full vf
    hy hn hk mark).mpr hit
  exact ch.1.choose_spec.2.1.2 _ _ _ yr ys ▸ nk

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
