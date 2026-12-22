import Formalizations.UniversalNull.OldOpen
import Formalizations.UniversalNull.FibrePrincipal
import Formalizations.UniversalNull.SampleExtension

/-! The old regular opens, with their finite Boolean operations, form a dense subalgebra of the new completion. -/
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
variable (oc : Cond_order_d M C S C) (ro : Regular_d M C S A R z)
    (alg : BooleanZF.Cba_d pairs A R z) {B' T' : N₁.Domain}
    (reg : Regular_d N₁ (e C) (e S) B' T' (e z)) (big : BooleanZF.Cba_d target B' T' (e z))

include oc ro alg reg big in
theoremₛ open_inclusion :
    ∃ h, Inclusion_d target (e A) (e R) (e z) B' T' (e z) h ∧
      (∀ a, N₁.mem a (e A) → Entry_d N₁ a a h) ∧
      ∀ b, N₁.mem b B' → b ≠ e z →
        ∃ x, N₁.mem x (e A) ∧ x ≠ e z ∧ ∃ y, Entry_d N₁ x y h ∧ Entry_d N₁ y b T' := by
  have sub : N₁.MemberSubset (e A) B' := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := (full _ _).mp ha
    exact old_member Z Z' e inj full ro reg hx
  let A' := e A
  obtainₛ h,fh,read := ⟪a ∈ A' ↦ b ∈ A' | b = a⟫ using target
  have id a (ha : N₁.mem a (e A)) := (read a a).mpr ⟨ha,rfl⟩
  have ff : N₁.IsSetFunctionFromTo target h (e A) B' :=
    ⟨fh.1,fh.2.1,fun a ha => ⟨a,sub a ha,id a ha⟩⟩
  refine ⟨h,⟨⟨ff,fun _ _ _ x y => ((read _ _).mp x).2.symm.trans ((read _ _).mp y).2⟩,
    id _ ((im).mpr alg.bot_mem),?_,?_⟩,id,?_⟩
  · intro a b u v au bv ab
    obtain ⟨ha,rfl⟩ := (read _ _).mp au
    obtain ⟨hb,rfl⟩ := (read _ _).mp bv
    obtain ⟨x,_,rfl⟩ := (full A _).mp ha
    obtain ⟨y,_,rfl⟩ := (full A _).mp hb
    exact (reg.2.2 _ _).mpr ⟨sub _ ha,sub _ hb,(image_subset_iff_l e inj full).mpr
      ((ro.2.2 _ _).mp ((edge _ _ _).mpr ab)).2.2⟩
  · intro a b u v au bv neg
    obtain ⟨ha,rfl⟩ := (read _ _).mp au
    obtain ⟨hb,rfl⟩ := (read _ _).mp bv
    obtain ⟨x,hx,rfl⟩ := (full A _).mp ha
    obtain ⟨y,_,rfl⟩ := (full A _).mp hb
    exact old_complement Z Z' e inj full oc ro alg reg big hx ((transfer_imp Z Z' e inj full).mpr neg)
  intro b hb nz
  obtain ⟨u,ub⟩ := nonempty_open Z' reg nz
  have ob := (reg.1 b).mp hb
  obtain ⟨p,hp,rfl⟩ := (full _ _).mp (ob.1 _ ub).1
  obtain_dep ⟨f,fn,law⟩ := principal_table Z oc ro
  obtain_dep ⟨X,hx,px⟩ := fn.2.2 _ hp
  have pr := transfer_principal Z Z' e inj full oc (law p X px)
  have a := (im).mpr hx
  exact ⟨e X,a,fun eq => reg.2.1 _ (eq ▸ pr.2.1),e X,id _ a,(reg.2.2 _ _).mpr
    ⟨sub _ a,hb,pr.2.2 b ob ub⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
