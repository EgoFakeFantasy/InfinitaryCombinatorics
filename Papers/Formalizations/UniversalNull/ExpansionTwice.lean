import Formalizations.UniversalNull.FullSlot
import Formalizations.UniversalNull.FactorImage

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

open RandomInput

theoremₛ expansion_image (sur : Function.Surjective e) (mem : ∀ x y, M.mem x y ↔ N₁.mem (e x) (e y))
    (h : RandomInput.Expand_d M w P X Y) :
    RandomInput.Expand_d N₁ (e w) (e P) (e X) (e Y) := by
  let ρ : Env M 4 := ⟨Surface.sp_cons Y (Surface.sp_cons X (Surface.sp_cons P (Surface.sp_cons w (Fin.elim0)))),fun _ => w⟩
  have he := (RandomInput.expand_sat_l M ρ (.bound 3) (.bound 2) (.bound 1) .newest).mpr h
  exact (RandomInput.expand_sat_l N₁ (image_env_l e ρ) (.bound 3) (.bound 2) (.bound 1) .newest).mp
    ((formula_image_l e sur mem _ ρ).mp he)

include inj full in
theoremₛ expansion_twice {Y' : N₁.Domain} (sub : M.MemberSubset X P)
    (h : RandomInput.Expand_d M w P X Y) (later : RandomInput.Expand_d N₁ (e w) P' (e X) Y') :
    RandomInput.Expand_d N₁ (e w) P' (e Y) Y' := by
  have mem {x y} : N₁.mem (e x) (e y) ↔ M.mem x y := image_member_l e inj full
  intro a
  refine (later _).trans (and_congr_right fun _ => ?_)
  constructor
  · intro tree n hn
    obtain_dep ⟨b,hb,ab⟩ := tree _ hn
    obtain_dep ⟨x,hx,rfl⟩ := (full _ _).mp hb
    exact ⟨e x,mem.mpr ((h _).mpr ⟨sub _ hx,fun i _ => ⟨x,hx,fun _ _ => Iff.rfl⟩⟩),ab⟩
  intro tree n hn
  obtain_dep ⟨b,hb,ab⟩ := tree _ hn
  obtain_dep ⟨i,hi,rfl⟩ := (full _ _).mp hn
  obtain_dep ⟨y,hy,rfl⟩ := (full _ _).mp hb
  obtain_dep ⟨x,hx,yx⟩ := ((h _).mp hy).2 i hi
  refine ⟨e x,mem.mpr hx,?_⟩
  intro j hj
  obtain_dep ⟨k,hk,rfl⟩ := (full _ _).mp hj
  exact (ab _ hj).trans (mem.trans ((yx _ hk).trans mem.symm))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
