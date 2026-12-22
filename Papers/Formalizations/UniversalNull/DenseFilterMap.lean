import Formalizations.UniversalNull.FilterPullback
import Formalizations.UniversalNull.Cylinder

/-! Extend synchronized values on a dense set to a complete homomorphism by taking the supremum of the values of all refinements. -/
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
open Insertion
open Birth
variable {Φ Ψ Λ Θ Γ Δ Φ₀ Ψ₀ : M.Domain}
    (alg : BooleanZF.Cba_d pairs A R o) (pos : PositivePart_d M A R o C S)
    (big : BooleanZF.Cba_d pairs D V z) (part : PositivePart_d M D V z E T)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {α₀ β₀ : M.Domain → Prop} (ga : Generic_d M C S C α₀) (gb : Generic_d M E T E β₀)
    (ff : fn h A D)
    (pull : ∀ β₀, Generic_d M E T E β₀ → ∃ α₀, Generic_d M C S C α₀ ∧
       ∀ x y, ent x y h → (α₀ x ↔ β₀ y))
variable (dense : ∀ x, M.mem x A → x ≠ o →
    ∃ i j, M.mem i A ∧ i ≠ o ∧ ent i x R ∧ M.mem j D ∧ ent i j Q)
    (sync : ∀ i j, M.mem i A → M.mem j D → ent i j Q → (α₀ i ↔ β₀ j))

variable (Λ₀ : kpair_convention_l.Interpretation M) in
set_predicate FilterEnvelope_d / filterEnvelope_m (A R D V Q x y) in M using Λ₀ :=
  ⟪∃ I, (∀ j, j ∈ I ↔ j ∈ D ∧ ∃ i ∈ A, entry_sat_l(i,x,R) ∧ entry_sat_l(i,j,Q)) ∧
    BooleanZF.bsup_sat_l(D,V,I,y)⟫

include big in
theoremₛ filter_envelope (A R Q : M.Domain) :
    ∃ h, fn h A D ∧ ∀ x y, ent x y h ↔ M.mem x A ∧ FilterEnvelope_d pairs A R D V Q x y := by
  obtainₛ h,ff,read := ⟪x ∈ A ↦ y ∈ D | filterEnvelope_sat_l(A,R,D,V,Q,x,y)⟫ using pairs
  case total =>
    intro x _
    obtainₛ I,cut := ⟪j ∈ D | ∃ i ∈ A, entry_sat_l(i,x,R) ∧ entry_sat_l(i,j,Q)⟫
    obtain_dep ⟨y,sup⟩ := big.sup I (fun _ a => ((cut _).mp a).1)
    exact ⟨y,I,cut,sup⟩
  case unique =>
    rintro x _ y t ⟨I,cut,sup⟩ ⟨J,cut',join⟩
    have eq := Z.1.eq_of_same_members I J fun i => (cut i).trans (cut' i).symm
    subst J
    exact big.order.antisymm _ _ sup.1 join.1 (sup.2.2 _ join.1 join.2.1) (join.2.2 _ sup.1 sup.2.1)
  case bound =>
    rintro _ _ _ ⟨_,_,sup⟩
    exact sup.1
  exact ⟨h,ff,read⟩

include alg pos big part ga gb dense sync in
theoremₛ envelope_hits (hx : M.mem x A) (env : FilterEnvelope_d pairs A R D V Q x y) :
    α₀ x ↔ β₀ y := by
  obtain_dep ⟨I,cut,sup⟩ := env
  rw [hit_join Z big part gb (fun _ a => ((cut _).mp a).1) sup]
  constructor
  · intro gx
    obtainₛ J,select := ⟪i ∈ C | entry_sat_l(i,x,R) ∧ ∃ j ∈ D, entry_sat_l(i,j,Q)⟫
    obtain_dep ⟨i,gi,hj⟩ := ga.meets x gx J (by
      intro r rx
      obtain ⟨hr,nr⟩ := (pos.1 _).mp rx.1
      obtain_dep ⟨i,j,ha,na,ir,hb,ij⟩ := dense r hr nr
      have ic := (pos.1 _).mpr ⟨ha,na⟩
      have ix := alg.order.trans _ _ _ ha hr hx ir ((pos.2 _ _).mp rx.2.2).2.2
      exact ⟨i,⟨ic,Insertion.proper Z ic,(pos.2 _ _).mpr ⟨ic,rx.1,ir⟩⟩,(select _).mpr ⟨ic,ix,j,hb,ij⟩⟩)
    obtain_dep ⟨ic,ix,j,hd,ij⟩ := (select _).mp hj
    have ha := ((pos.1 _).mp ic).1
    exact ⟨j,(sync _ _ ha hd ij).mp gi,(cut _).mpr ⟨hd,i,ha,ix,ij⟩⟩
  rintro ⟨j,gj,hj⟩
  obtain_dep ⟨hd,i,hi,ix,ij⟩ := (cut _).mp hj
  exact lift_hit Z alg pos ga ((sync _ _ hi hd ij).mpr gj) hx ix

include alg pos big part onto dense in
theoremₛ transfer_from_dense
    (lift : ∀ β₀, Generic_d M E T E β₀ → ∃ α₀, Generic_d M C S C α₀ ∧
      ∀ i j, M.mem i A → M.mem j D → ent i j Q → (α₀ i ↔ β₀ j)) :
    ∃ h, BooleanZF.Cbh_d pairs A R o D V z h ∧
      ∀ α₀ β₀, Generic_d M C S C α₀ → Generic_d M E T E β₀ →
        (∀ i j, M.mem i A → M.mem j D → ent i j Q → (α₀ i ↔ β₀ j)) →
        ∀ x y, ent x y h → (α₀ x ↔ β₀ y) := by
  obtain_dep ⟨h,ff,rule⟩ := filter_envelope Z big A R Q
  have law α₀ β₀ (ga : Generic_d M C S C α₀) (gb : Generic_d M E T E β₀)
      (good : ∀ i j, M.mem i A → M.mem j D → ent i j Q → (α₀ i ↔ β₀ j))
      x y (xy : ent x y h) : α₀ x ↔ β₀ y :=
    envelope_hits Z alg pos big part ga gb dense good ((rule _ _).mp xy).1 ((rule _ _).mp xy).2
  refine ⟨h,hom_by_filters Z alg pos big part enum onto ff ?_,law⟩
  intro β₀ gb
  obtain ⟨α₀,ga,good⟩ := lift β₀ gb
  exact ⟨α₀,ga,law α₀ β₀ ga gb good⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
