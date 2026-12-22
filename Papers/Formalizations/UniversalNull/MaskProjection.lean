import Formalizations.UniversalNull.RestrictionMap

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

include Z' inj full in
theoremₛ restrict_projection (pg : Projection_d pairs U R C S g)
    (src : ∀ p, N₁.mem p Q' → ∃ x, M.mem x U ∧ e x = p)
    (dst : ∀ a, N₁.mem a P' → ∃ x, M.mem x C ∧ e x = a)
    (oq : ∀ p q, N₁.mem (e p) Q' → N₁.mem (e q) Q' →
      (Entry_d N₁ (e p) (e q) R' ↔ ent p q R))
    (op : ∀ x y, N₁.mem (e x) P' → N₁.mem (e y) P' →
      (Entry_d N₁ (e x) (e y) S' ↔ ent x y S))
    (keep : ∀ p x, ent p x g → (N₁.mem (e p) Q' ↔ N₁.mem (e x) P')) :
    ∃ h, Projection_d target Q' R' P' S' h ∧
      ∀ y x, Entry_d N₁ y x h ↔ N₁.mem y Q' ∧ Entry_d N₁ y x (e g) := by
  let g' := e g
  have eg : N₁.IsSetFunctionFromTo target (e g) (e U) (e C) := image_function_l e inj full pg.1
  obtainₛ h,fh,read := ⟪p ∈ Q' ↦ x ∈ P' | entry_sat_l(p,x,g')⟫ using target
  case total =>
    intro p hp
    obtain_dep ⟨q,hq,rfl⟩ := src _ hp
    obtain_dep ⟨x,_,qx⟩ := pg.1.2.2 _ hq
    exact ⟨e x,(edge _ _ _).mp qx⟩
  case unique => exact fun _ _ _ _ => eg.1.2 _ _ _
  case bound =>
    intro p x hp px
    obtain_dep ⟨a,b,ab,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full px
    exact (keep _ _ ab).mp hp
  refine ⟨h,⟨fh,?_,?_,?_⟩,read⟩
  · intro x hx
    obtain_dep ⟨i,hi,rfl⟩ := dst _ hx
    obtain_dep ⟨p,_,pi⟩ := pg.2.1 _ hi
    have hp := (keep _ _ pi).mpr hx
    exact ⟨e p,hp,(read _ _).mpr ⟨hp,(edge _ _ _).mp pi⟩⟩
  · intro p q x y px qy pq
    obtain_dep ⟨a,i,ai,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full ((read _ _).mp px).2
    obtain_dep ⟨b,j,bj,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full ((read _ _).mp qy).2
    exact (op _ _ (fh.output_mem_of_pairMember px) (fh.output_mem_of_pairMember qy)).mpr
      (pg.2.2.1 _ _ _ _ ai bj ((oq _ _ ((read _ _).mp px).1 ((read _ _).mp qy).1).mp pq))
  intro p x px y hy yx
  obtain_dep ⟨a,i,ai,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full ((read _ _).mp px).2
  obtain_dep ⟨j,hj,rfl⟩ := dst _ hy
  obtain_dep ⟨b,_,ba,bj⟩ := pg.2.2.2 _ _ ai _ hj
    ((op _ _ hy (fh.output_mem_of_pairMember px)).mp yx)
  have hb := (keep _ _ bj).mpr hy
  exact ⟨e b,hb,(oq _ _ hb ((read _ _).mp px).1).mpr ba,
    (read _ _).mpr ⟨hb,(edge _ _ _).mp bj⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
