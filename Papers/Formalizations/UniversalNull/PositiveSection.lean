import Formalizations.UniversalNull.AdjointProjection
import Formalizations.UniversalNull.PositiveGround
import Formalizations.UniversalNull.AdjointSection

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
open Forest Insertion
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
open Samples Samples.Pricing
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D V D
local_alias "ezD" => preserves_zfc_l od Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)
variable (reg : Regular_d M D V B T z) (alg : BooleanZF.Cba_d pairs B T z)
    (pos : ∀ x, M.mem x U ↔ M.mem x B ∧ x ≠ z) (ord : Cond_order_d M U T U)
    {Ξ : M.Domain → Prop} (gg : Generic_d M U T U Ξ)

include reg alg pos hb in
theoremₛ positive_opens :
    Cond_order_d M U T U ∧ M.mem D U ∧ ∀ x, M.mem x U → ent x D T := by
  have hd := (reg.1 D).mpr (full_open Z D V)
  have hu := (pos _).mpr ⟨hd,fun eq => reg.2.1 _ (eq ▸ hb)⟩
  have sub x (hx : M.mem x U) := ((pos _).mp hx).1
  have inner x (hx : M.mem x B) p (hp : M.mem p x) := (((reg.1 _).mp hx).1 _ hp).1
  refine ⟨⟨fun x hx => alg.order.refl _ (sub _ hx),fun x y t hx hy ht =>
    alg.order.trans _ _ _ (sub _ hx) (sub _ hy) (sub _ ht),?_⟩,hu,
    fun x hx => (reg.2.2 _ _).mpr ⟨sub _ hx,hd,inner _ (sub _ hx)⟩⟩
  intro p _ bad
  exact (Insertion.proper Z (inner _ ((reg.2.2 _ _).mp bad).2.1 _ hu) rfl).elim

include alg pos in
theoremₛ positive_section (big : BooleanZF.Cba_d pairs A R z) (hom : BooleanZF.Cbh_d pairs B T z A R z L)
    (mono : ∀ X Y y, ent X y L → ent Y y L → X = Y)
    (raw : ∀ p, M.mem p C ↔ M.mem p A ∧ p ≠ z) :
    ∃ g I, Projection_d pairs C R U T g ∧
      (∀ p x, ent p x g ↔ M.mem p C ∧ BooleanZF.Badj_d pairs B T A R L p x) ∧
      Section_d pairs C R U T g I ∧ (∀ x p, ent x p I ↔ M.mem x U ∧ ent x p L) := by
  obtain_dep ⟨g,pg,adj⟩ := positive_projection Z alg big hom mono pos raw
  obtainₛ I,fi,rule := ⟪x ∈ U ↦ p ∈ C | entry_sat_l(x,p,L)⟫ using pairs
  case total =>
    intro x hx
    obtain_dep ⟨p,_,xp⟩ := hom.function.2.2 _ ((pos _).mp hx).1
    exact ⟨p,xp⟩
  case unique => exact fun _ _ _ _ => hom.function.1.2 _ _ _
  case bound =>
    intro x p hx xp
    exact (raw _).mpr ⟨hom.function.output_mem_of_pairMember xp,fun eq =>
      ((pos _).mp hx).2 (mono _ _ _ xp (eq.symm ▸ hom.zero))⟩
  refine ⟨g,I,pg,adj,⟨fi,?_,?_⟩,rule⟩
  · intro x p xp
    exact (adj _ _).mpr ⟨fi.output_mem_of_pairMember xp,adjoint_image Z alg big hom mono
      ((rule _ _).mp xp).2⟩
  exact fun _ _ _ _ pi jq => ((adj _ _).mp pi).2.2.2 _ _ ((rule _ _).mp jq).2

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
