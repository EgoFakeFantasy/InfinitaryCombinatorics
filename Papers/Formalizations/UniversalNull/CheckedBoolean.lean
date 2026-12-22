import Formalizations.UniversalNull.CheckedState
import Formalizations.UniversalNull.BooleanSplit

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
open Samples
local_alias "im" => image_member_l e inj full
include inj full

theoremₛ reflect_meet (meet : BooleanZF.Meet_d target (e A) (e R) (e x) (e y) (e d)) :
    BooleanZF.Meet_d pairs A R x y d :=
  ⟨(im).mp meet.1,fun u hu => (edge u d R).trans
    ((meet.2 _ ((im).mpr hu)).trans (and_congr (edge u x R).symm (edge u y R).symm))⟩

theoremₛ transfer_imp :
    BooleanZF.Imp_d pairs A R x y t ↔ BooleanZF.Imp_d target (e A) (e R) (e x) (e y) (e t) := by
  constructor
  · intro imp
    refine ⟨(im).mpr imp.1,?_⟩
    intro v hv
    obtain ⟨a,ha,rfl⟩ := (full _ _).mp hv
    refine (edge a t R).symm.trans ((imp.2 _ ha).trans ?_)
    constructor
    · intro h u m
      obtain ⟨d,_,rfl⟩ := (full _ _).mp m.1
      exact (edge _ _ _).mp (h d (reflect_meet Z Z' e inj full m))
    exact fun h d m => (edge _ _ _).mpr (h _ (Birth.checked_meet Z Z' e inj full m))
  intro imp
  refine ⟨(im).mp imp.1,?_⟩
  intro a ha
  refine (edge a t R).trans ((imp.2 _ ((im).mpr ha)).trans ?_)
  constructor
  · exact fun h d m => (edge _ _ _).mpr (h _ (Birth.checked_meet Z Z' e inj full m))
  intro h u m
  obtain ⟨d,_,rfl⟩ := (full _ _).mp m.1
  exact (edge _ _ _).mp (h d (reflect_meet Z Z' e inj full m))

theoremₛ checked_boolean (alg : BooleanZF.Boolean_d pairs A R z) :
    FiniteBoolean_d target (e A) (e R) (e z) := by
  refine ⟨Birth.checked_algebra_finite Z Z' e inj full alg,?_,?_⟩
  · intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := (full _ _).mp ha
    obtain ⟨y,hy,rfl⟩ := (full _ _).mp hb
    obtain_dep ⟨t,imp⟩ := alg.imp _ _ hx hy
    exact ⟨e t,(transfer_imp Z Z' e inj full).mp imp⟩
  intro a ha b c ab bc
  obtain ⟨x,hx,rfl⟩ := (full _ _).mp ha
  obtain ⟨y,_,rfl⟩ := (full _ _).mp ab.1
  obtain ⟨t,_,rfl⟩ := (full _ _).mp bc.1
  exact congrArg e (alg.double_neg x y t hx ((transfer_imp Z Z' e inj full).mpr ab)
    ((transfer_imp Z Z' e inj full).mpr bc))

theoremₛ transfer_finite_boolean (alg : BooleanZF.Cba_d pairs A R z) :
    FiniteBoolean_d target (e A) (e R) (e z) :=
  checked_boolean Z Z' e inj full alg.toBoolean_d

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
