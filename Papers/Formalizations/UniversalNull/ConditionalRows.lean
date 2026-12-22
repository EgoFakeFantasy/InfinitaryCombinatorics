import Formalizations.UniversalNull.ConditionalVoter

/-! Take all the threshold events of the old variable on a single trial panel for the conditional state. -/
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

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate ChargeTestRow_d / chargeTestRow_m (g i w J F V h H T) bound in M using Λ :=
  ⟪∃ v r s, entry_sat_l(i,v,V) ∧ entry_sat_l(i,r,h) ∧ Pricing.column_sat_l(w,J,F,T,v,g) ∧
    Average.mean_sat_l(w,H,g,s) ∧ valueEq_sat_l(r,s)⟫

include cuts mix paid co in
theoremₛ conditional_rows :
    ∃ G L, Profiles_d pairs w n.val J G ∧ Profiles_d pairs w J n.val L ∧
      Transposed_d M n.val J G L ∧ RowMeans_d pairs w n.val H h G ∧
      ∀ j, M.mem j J → ∀ U g, ent j U F → ent j g L →
        ∀ i, M.mem i n.val → ∀ v r, ent i v V → ent i r g → Reading_d pairs w T U v r := by
  let η := (((((((Definable.nilEnv w).push T).push H).push h).push V).push F).push J).push w
  let φ : BinarySchema 7 := {code := closedₛ[chargeTestRow_m_freeClosed] chargeTestRow_m}
  have first i g : φ.denote η i g ↔ ChargeTestRow_d pairs g i w J F V h H T :=
    readₛ chargeTestRow_sat_l pairs Z.1 ((η.push i).push g)
  obtain_dep ⟨_,G,fg,law⟩ := ZFC.collect_choice_l pairs Z φ η n.val (by
    intro i hi
    obtain_dep ⟨r,ir,_⟩ := paid i hi
    obtain_dep ⟨v,iv,vr⟩ := (co _ _).mp ir
    obtain_dep ⟨g,s,col,mean,eq⟩ := mix _ _ vr
    exact ⟨g,(first i g).mpr ⟨v,r,s,iv,ir,col,mean,eq⟩⟩)
  have p : Profiles_d pairs w n.val J G := by
    intro i hi
    obtain_dep ⟨g,_,ig⟩ := fg.2.2 _ hi
    obtain_dep ⟨_,_,_,_,_,col,_⟩ := (first _ _).mp (law _ _ ig)
    exact ⟨g,ig,col.1,fun _ ix => fg.1.2 _ _ _ ix ig⟩
  obtain_dep ⟨L,q,flip'⟩ := transpose_profiles Z p
  refine ⟨G,L,p,q,flip',?_,?_⟩
  · intro i hi r g ir ig
    obtain_dep ⟨_,b,s,_,ib,_,mean,eq⟩ := (first _ _).mp (law _ _ ig)
    have e := ((paid i hi).choose_spec.2.2 b ib).trans ((paid i hi).choose_spec.2.2 r ir).symm
    exact ⟨s,mean,e ▸ eq⟩
  intro j hj U g ju jg i hi v r iv ir
  obtain_dep ⟨a,_,ia⟩ := fg.2.2 _ hi
  obtain_dep ⟨u,_,_,iu,_,col,_⟩ := (first _ _).mp (law _ _ ia)
  obtain rfl := cuts.1.1.2 _ _ _ iu iv
  exact col.2 _ hj _ _ ju ((flip' _ hi _ hj _ _ _ ia jg).mpr ir)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
