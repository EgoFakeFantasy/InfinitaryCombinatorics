import Formalizations.UniversalNull.MeanComparison
import Formalizations.UniversalNull.PullDigits

/-! Two distinct marks at the same mesh cannot have a common positive refinement in either reading. -/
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
variable (cuts : DigitCuts_d pairs w B S z T x n.val V)
    (pan : Panel_d pairs B S z J F)
    (col : Column_d pairs w J F T x f)
    (cost : Charge_d pairs w B S z σ)
    (paid : Profile_d pairs w n.val h)
    (read : ∀ i r, ent i r h ↔ ∃ v, ent i v V ∧ ent v r σ)
open Forest Insertion
variable (ord : Cond_order_d M D R D) (reg : Forest.Regular_d M D R B S z)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b R)

include Z ord reg onto in
theoremₛ mark_pair (hd : M.mem d B) (dy : ent d Y S) (dw : ent d W S) (nz : d ≠ z) :
    ∃ Ω, Generic_d M D R D Ω ∧ (∃ p, Ω p ∧ M.mem p Y) ∧ ∃ p, Ω p ∧ M.mem p W := by
  obtain_dep ⟨p,pd⟩ := nonempty_open Z reg nz
  have hp := (((reg.1 _).mp hd).1 _ pd).1
  obtain_dep ⟨Ω,gen,gp⟩ := internal_generic_l ord enum onto hp (Insertion.proper Z hp)
  exact ⟨Ω,gen,⟨p,gp,((reg.2.2 _ _).mp dy).2.2 p pd⟩,⟨p,gp,((reg.2.2 _ _).mp dw).2.2 p pd⟩⟩

include ord reg onto hx in
theoremₛ separate_payoffs (real : Realizations Z D R w A V o L T) :
    SeparateMarks_d M w B S z T x := by
  intro n hn k hk l hl Y _ W _ mk ml d hd dy dw nz
  obtain_dep ⟨Ω,gen,hy,hw⟩ := mark_pair Z ord reg enum onto hd dy dw nz
  obtain_dep ⟨_,e,_,_,inj,full,_,law,read⟩ := real Ω gen
  obtain_dep ⟨r,pay⟩ := law.1 _ ((image_member_l e inj full).mpr hx)
  exact inj (pay.1.1.1.2 _ _ _ ((read _ hx _ pay _ hn _ hk _ mk).mp hy)
    ((read _ hx _ pay _ hn _ hl _ ml).mp hw))

include Z ord reg onto hb top hx in
theoremₛ separate_charge (nt : NamedCharge_d M w D R b A V o t)
    (truth : TruthDigits_d M w D R b t A B T) :
    SeparateMarks_d M w B S z T x := by
  intro n hn k hk l hl Y _ W _ mk ml d hd dy dw nz
  obtain_dep ⟨Ω,gen,hy,hw⟩ := mark_pair Z ord reg enum onto hd dy dw nz
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  have gb := gen.upward _ _ gp hb (top _ (gen.proper _ gp).1)
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l ord zf gen gb
  obtain_dep ⟨H,vh⟩ := name_value_l (R := R) (z := D) (U := Ω) nt.1
  have ch := read_charge Z ord gen hb top e chk nt vh
  obtain_dep ⟨r,xr,nk⟩ := (read_true_digit Z ord gen hb top truth e chk inj full vh hx hn hk mk).mpr hy
  obtain_dep ⟨s,xs,nl⟩ := (read_true_digit Z ord gen hb top truth e chk inj full vh hx hn hl ml).mpr hw
  obtain rfl := ch.1.choose_spec.2.1.2 _ _ _ xr xs
  exact inj ((ch.2.1 _ _ xr).1.1.1.2 _ _ _ nk nl)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
