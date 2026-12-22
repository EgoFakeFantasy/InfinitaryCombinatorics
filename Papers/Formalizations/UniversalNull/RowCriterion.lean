import Formalizations.UniversalNull.RowSurvival
import Formalizations.UniversalNull.LiveRestriction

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
variable (oa : Cond_order_d M A R A) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs A R D V f) {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
    (map : Dmap_d C S C A R A h)
local_alias "accept" => Accepted M f Ω
variable (od : Cond_order_d M D V D) (ou : Cond_order_d M U T U)
    (low : Dmap_d U T U D V D k)
    {Γ : M.Domain → Prop} (gg : Generic_d M U T U Γ)
    (push : ∀ i, Ω i ↔ M.mem i D ∧ ∃ u j, Γ u ∧ ent u j k ∧ ent j i V)

def TestsRows (M : Structure.{u}) (D V f S h k H : M.Domain) : Prop :=
  ∀ u x i a j, ent u i k → ent x a h → ent a j f →
    ((∃ y, ent y x S ∧ ent u y H) ↔ Cmp_d M D V D i j)

variable (test : TestsRows M D V f S h k H)

include od pr gen map low gg push test in
theoremₛ survives_image (xa : ent x a h) : SurvivesRows M C S H Γ x ↔ accept a := by
  obtain_dep ⟨j,hj,aj⟩ := pr.1.2.2 _ (map.domain _ _ xa).2.1
  rw [live_at Z pr aj,gen.mem_iff_compatible_l zf od hj]
  constructor
  · intro survives r gr
    obtain_dep ⟨hr,u,i,gu,ui,ir⟩ := (push _).mp gr
    obtain_dep ⟨s,si,sj⟩ := (test _ _ _ _ _ ui xa aj).mp (survives.2 u gu)
    exact ⟨s,⟨si.1,si.2.1,od.trans _ _ _ si.1 (low.domain _ _ ui).2.1 hr si.2.2 ir⟩,sj⟩
  intro hits
  refine ⟨(map.domain _ _ xa).1.1,?_⟩
  intro u gu
  obtain_dep ⟨i,ui⟩ := low.total _ (gg.proper _ gu).1 (gg.proper _ gu).2
  have hi := (low.domain _ _ ui).2.1
  exact (test _ _ _ _ _ ui xa aj).mpr (hits _ ((push _).mpr ⟨hi,u,i,gu,ui,od.refl _ hi⟩))

include od pr gen map low gg push test in
theoremₛ survivors (v : N₁.Domain) :
    (∃ x, SurvivesRows M C S H Γ x ∧ e x = v) ↔ ∃ p a, ent p a h ∧ accept a ∧ e p = v := by
  constructor
  · rintro ⟨x,sx,rfl⟩
    obtain_dep ⟨a,xa⟩ := map.total x sx.1 (proper Z sx.1)
    exact ⟨x,a,xa,(survives_image Z pr gen map od low gg push test xa).mp sx,rfl⟩
  rintro ⟨x,a,xa,aa,rfl⟩
  exact ⟨x,(survives_image Z pr gen map od low gg push test xa).mpr aa,rfl⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
