import Formalizations.UniversalNull.ReflectedSums
import Formalizations.UniversalNull.PullDigits
import Formalizations.UniversalNull.FiniteReadings

/-! Every voter inherits the generic finite estimates. The witness generic depends on the voter and the mesh. -/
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

/-- Test the inner expectation before choosing the representing panel. The section
or second state is read at a fixed event y. -/
def ConditionalValue (b t w A E o X x Q y : M.Domain) : Prop :=
  ∀ Γ, ∀ gs : Generic_d M D R D Γ,
    ∃ (e : M.Domain → (atD Γ).Domain) (a s : (atD Γ).Domain),
      chkD Γ e ∧ Function.Injective e ∧
      (∀ q v, (atD Γ).mem v (e q) ↔ ∃ i, M.mem i q ∧ e i = v) ∧ valD Γ t a ∧
      Expected_d (interp (ezD gs)) (e w) (e A) (e E) (e o) a (e X) (e x) s ∧
      ∀ n, M.mem n w → ∀ k, M.mem k w → ∀ Y, Mark_d M Q y n k Y →
        (∃ p, Γ p ∧ M.mem p Y) → Entry_d (atD Γ) (e n) (e k) s

include st reg pg read ord onto hb top nt truth in
theoremₛ conditional_voter
    (cuts : DigitCuts_d pairs w A E o X x n.val V)
    (integral : ConditionalValue Z ord b t w A E o X x Q y)
    (val : Reading_d pairs w Q U y r) :
    Near (digit val.1 n * n) (total Z pg n (fun _ h => h) n.small) (n+(n+(n+n))) := by
  let k := digit val.1 n
  obtain_dep ⟨W,wu,m⟩ := (val.2 _ n.mem _ k.mem).mp (digit_entry val.1 n)
  obtain_dep ⟨Γ,gs,hit,same⟩ := simultaneous_digits Z hw n ord reg enum onto st cuts.1 pg read wu
  obtain_dep ⟨e,a,s,chk,inj,full,va,est,read'⟩ := integral Γ gs
  have nat := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l (ezD gs))) hw
  have price := read_charge Z ord gs hb top e chk nt va
  apply reflect_estimate Z hw n (ezD gs) e inj full nat k pg cuts price est
    (read' _ n.mem _ k.mem _ m hit)
  intro i hi v iv
  obtain_dep ⟨Y,mark,met⟩ := same _ hi _ _ _ iv (voter_entry Z pg hi)
    (digit_entry (voter_real Z pg hi) n)
  exact (read_true_digit Z ord gs hb top truth e chk inj full va
    (cuts.1.output_mem_of_pairMember iv) n.mem (term Z pg n hi).mem mark).mpr met

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
