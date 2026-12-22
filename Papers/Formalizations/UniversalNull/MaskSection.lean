import Formalizations.UniversalNull.MaskProjection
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
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (e : M.Domain → N₁.Domain)
    (inj : Function.Injective e) (full : ∀ q v, N₁.mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
    {P' Q' S' R' : N₁.Domain}
local_alias "target" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l e inj full (KP.exists_pair kp) Z'.1
variable {H' : N₁.Domain} {Ξ : N₁.Domain → Prop}
    (pg : Projection_d pairs U R C S g)
    (src : ∀ p, N₁.mem p Q' → ∃ x, M.mem x U ∧ e x = p)
    (oq : ∀ p q, N₁.mem (e p) Q' → N₁.mem (e q) Q' →
      (Entry_d N₁ (e p) (e q) R' ↔ ent p q R))
    (keep : ∀ p x, ent p x g → (N₁.mem (e p) Q' ↔ N₁.mem (e x) P'))
    (rule : ∀ y x, Entry_d N₁ y x H' ↔ N₁.mem y Q' ∧ Entry_d N₁ y x (e g))
    (gg : Generic_d N₁ P' S' P' Ξ)

include Z' inj full oq keep rule in
theoremₛ restrict_section (sec : Section_d pairs U R C S g I)
    (dst : ∀ a, N₁.mem a P' → ∃ x, M.mem x C ∧ e x = a)
    (op : ∀ x y, N₁.mem (e x) P' → N₁.mem (e y) P' →
      (Entry_d N₁ (e x) (e y) S' ↔ ent x y S)) :
    ∃ L', Section_d target Q' R' P' S' H' L' ∧
      ∀ x y, Entry_d N₁ x y L' ↔ N₁.mem x P' ∧ Entry_d N₁ x y (e I) := by
  let I' := e I
  have ei : N₁.IsSetFunctionFromTo target (e I) (e C) (e U) := image_function_l e inj full sec.1
  obtainₛ L',fl,read := ⟪x ∈ P' ↦ y ∈ Q' | entry_sat_l(x,y,I')⟫ using target
  case total =>
    intro x hx
    obtain_dep ⟨p,hp,rfl⟩ := dst _ hx
    obtain_dep ⟨y,_,py⟩ := sec.1.2.2 _ hp
    exact ⟨e y,(edge _ _ _).mp py⟩
  case unique => exact fun _ _ _ _ => ei.1.2 _ _ _
  case bound =>
    intro x y hx xy
    obtain_dep ⟨i,p,ip,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full xy
    exact (keep _ _ (sec.2.1 _ _ ip)).mpr hx
  refine ⟨L',⟨fl,?_,?_⟩,read⟩
  · intro x y xy
    obtain_dep ⟨i,p,ip,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full ((read _ _).mp xy).2
    exact (rule _ _).mpr ⟨fl.output_mem_of_pairMember xy,(edge _ _ _).mp (sec.2.1 _ _ ip)⟩
  intro p i j q pi jq
  obtain_dep ⟨a,x,ax,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full ((rule _ _).mp pi).2
  obtain_dep ⟨y,b,yb,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full ((read _ _).mp jq).2
  have ha := ((rule _ _).mp pi).1
  exact (oq _ _ ha (fl.output_mem_of_pairMember jq)).trans ((sec.2.2 _ _ _ _ ax yb).trans
    (op _ _ ((keep _ _ ax).mp ha) ((read _ _).mp jq).1).symm)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
