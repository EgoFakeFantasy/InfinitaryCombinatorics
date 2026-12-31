import Formalizations.UniversalNull.BoxArrow
import Formalizations.UniversalNull.PullState
import Formalizations.UniversalNull.PayoffTable

/-! A name for the evaluation of a charge along any old function, including maps which need not preserve the unit. -/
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

open Forest Insertion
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
open Compression
local_alias "agreeAt" => PriceAgreement Z (D := D) (R := R) b t u
variable (hom : Bh_d pairs B S z A E o h) (ha : M.mem a A) (box : BoxArrow_d pairs B A E h a j)
local_alias "viewAlong" => NamedCompositeView Z (D := D) (V := R) b t j

variable (M : Structure.{u}) in
set_predicate PriceComposite_d / priceComposite_m (u j t) bound in M :=
  ⟪composite_sat_l(j,t,u)⟫

theoremₛ price_composite (fj : fn j B A) (ft : fn t A P) :
    ∃ u, Composite_d M j t u := by
  obtainₛ u,fu,rule := ⟪t ∘ j⟫ via fj,ft
  exact ⟨u,fun x r => (rule _ _).trans ⟨And.right,fun ⟨y,xy,yr⟩ =>
    ⟨fj.input_mem_of_pairMember xy,y,xy,yr⟩⟩⟩

include ord hb top nt in
theoremₛ composite_name (fj : fn j B A) :
    ∃ u, Name_d M D u ∧ viewAlong u := by
  obtain_dep ⟨m,cm,nm,_⟩ := zf_check_l M zf hb j
  let φ : UnarySchema 2 := {code := closedₛ[priceComposite_m_freeClosed] priceComposite_m}
  let ρ : Env M 2 := ⟨Surface.sp_cons m (Surface.sp_cons t (Fin.elim0)),fun _ => D⟩
  have names : ∀ i, Name_d M D (ρ.bound i) := Fin.cases nm (Fin.cases nt.1 (fun i => i.elim0))
  obtain_dep ⟨u,nu,pick⟩ := choose_value Z ord φ ρ names
  refine ⟨u,nu,?_⟩
  intro Γ gs e chk inj all H K vh vk
  let η : Env (atD Γ) 2 := ⟨Surface.sp_cons (e j) (Surface.sp_cons H (Fin.elim0)),fun _ => H⟩
  have vals : ∀ i, valD Γ (ρ.bound i) (η.bound i) :=
    Fin.cases (chk _ _ cm) (Fin.cases vh (fun i => i.elim0))
  have law (Y : (atD Γ).Domain) : Formula.satisfies (η.push Y) φ.code.erase ↔
      Composite_d (atD Γ) (e j) H Y := by
    have eq : φ.code.erase = priceComposite_m :=
      Definitional.ClosedFormula.erase_of_open priceComposite_m priceComposite_m_freeClosed
    rw [eq]
    exact priceComposite_sat_l (atD Γ) (ezD gs).1 (η.push Y)
  have ch := read_charge Z ord gs hb top e chk nt vh
  obtain_dep ⟨Y,good⟩ := price_composite (ezD gs) (image_function_l e inj all fj) ch.1.choose_spec.2
  exact (law _).mp (pick Γ gs η vals K vk ⟨Y,(law _).mpr good⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
