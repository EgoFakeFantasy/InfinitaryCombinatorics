import Formalizations.UniversalNull.ChargeTruth
import Formalizations.UniversalNull.SampleExtension

/-! Extend the sampled ultrafilters while requiring them all to contain an additional filter base. -/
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

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate LiftOver_d / liftOver_m (V j F D h o S B) bound in M using I₀ :=
  ⟪Samples.lift_sat_l(B,S,o,h,F,j,V) ∧ D ⊆ V⟫

include hw alg big inc base compat pan good in
theoremₛ panel_over : ∃ G, Panel_d pairs B S o J G ∧
    (∀ x y, ent x y h → ∀ j, M.mem j J → (Vote_d M F x j ↔ Vote_d M G y j)) ∧
    ∀ d, M.mem d D → ∀ j, M.mem j J → Vote_d M G d j := by
  obtain_dep ⟨_,_,ff,states⟩ := pan
  obtainₛ Q,sp := ⟪𝒫(B)⟫
  let η := ((((((Definable.nilEnv w).push B).push S).push o).push h).push D).push F
  let φ : BinarySchema 6 := {code := closedₛ[liftOver_m_freeClosed] liftOver_m}
  have read j V : φ.denote η j V ↔ LiftOver_d pairs V j F D h o S B :=
    readₛ liftOver_sat_l pairs Z.1 ((η.push j).push V)
  obtain_dep ⟨G,fg,law⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := J) (Y := Q) (by
    intro j hj
    obtain_dep ⟨U,_,ju⟩ := ff.2.2 _ hj
    obtain_dep ⟨C,image,cut⟩ := state_image_base Z inc (states _ _ ju)
    obtain_dep ⟨V,sv,cv,dv⟩ := joint_in_model Z w B S o C D hw ((boolean_iff Z).mpr big).1
      image base (by
        intro y hy
        obtain_dep ⟨_,x,hx,xy⟩ := (cut y).mp hy
        exact compat _ _ xy (good j hj _ ⟨U,ju,hx⟩))
    have keep := state_image_iff Z ((boolean_iff Z).mpr alg).1 inc (states _ _ ju) sv
      (fun x y xy hx => cv _ ((cut _).mpr ⟨inc.1.1.output_mem_of_pairMember xy,x,hx,xy⟩))
    exact ⟨V,(sp _).mpr sv.1.1,(read _ _).mpr
      ⟨⟨sv,fun W jw => (ff.1.2 _ _ _ ju jw) ▸ keep⟩,dv⟩⟩)
  have spec j V jv := (read _ _).mp (law j V jv)
  refine ⟨G,⟨Q,sp,fg,fun _ _ jv => (spec _ _ jv).1.1⟩,?_,?_⟩
  · intro x y xy j hj
    constructor
    · rintro ⟨U,ju,xu⟩
      obtain_dep ⟨V,_,jv⟩ := fg.2.2 j hj
      exact ⟨V,jv,((spec _ _ jv).1.2 U ju x y xy).mp xu⟩
    rintro ⟨V,jv,yv⟩
    obtain_dep ⟨U,_,ju⟩ := ff.2.2 j hj
    exact ⟨U,ju,((spec _ _ jv).1.2 U ju x y xy).mpr yv⟩
  intro d hd j hj
  obtain_dep ⟨V,_,jv⟩ := fg.2.2 j hj
  exact ⟨V,jv,(spec _ _ jv).2 _ hd⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
