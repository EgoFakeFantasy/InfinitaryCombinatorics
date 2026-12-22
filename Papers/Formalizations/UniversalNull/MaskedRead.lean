import Formalizations.UniversalNull.MaskProjection
import Formalizations.UniversalNull.TwinProjection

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

include Z' inj full pg src oq keep rule gg in
theoremₛ masked_read {N₂ : Structure.{u}} (j : N₁.Domain → N₂.Domain) (ji : Function.Injective j)
    {L' T' : N₂.Domain}
    (read : ∀ y, N₂.mem y L' ↔
      ∃ p, M.mem p U ∧ Accepted M g (fun x => Ξ (e x)) p ∧ j (e p) = y)
    (ord : ∀ p q, N₂.mem (j (e p)) L' → N₂.mem (j (e q)) L' →
      (Entry_d N₂ (j (e p)) (j (e q)) T' ↔ ent p q R)) :
    (∀ y, N₂.mem y L' ↔ ∃ x, N₁.mem x Q' ∧ Accepted N₁ H' Ξ x ∧ j x = y) ∧
    ∀ x y, N₂.mem (j x) L' → N₂.mem (j y) L' →
      (Entry_d N₂ (j x) (j y) T' ↔ Entry_d N₁ x y R') := by
  have change y : N₂.mem y L' ↔ ∃ x, N₁.mem x Q' ∧ Accepted N₁ H' Ξ x ∧ j x = y := by
    refine (read _).trans ?_
    constructor
    · rintro ⟨p,_,⟨q,pq,gq⟩,rfl⟩
      have hp := (keep _ _ pq).mpr (gg.proper _ gq).1
      exact ⟨e p,hp,⟨e q,(rule _ _).mpr ⟨hp,(edge _ _ _).mp pq⟩,gq⟩,rfl⟩
    rintro ⟨x,_,⟨y,xy,gy⟩,rfl⟩
    obtain_dep ⟨p,q,pq,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full ((rule _ _).mp xy).2
    exact ⟨p,pg.1.input_mem_of_pairMember pq,⟨q,pq,gy⟩,rfl⟩
  refine ⟨change,?_⟩
  have pre x (hx : N₂.mem (j x) L') : N₁.mem x Q' := by
    obtain_dep ⟨y,hy,_,eq⟩ := (change _).mp hx
    exact ji eq ▸ hy
  intro x y hx hy
  obtain_dep ⟨p,_,rfl⟩ := src _ (pre x hx)
  obtain_dep ⟨q,_,rfl⟩ := src _ (pre y hy)
  exact (ord _ _ hx hy).trans (oq _ _ (pre _ hx) (pre _ hy)).symm

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
