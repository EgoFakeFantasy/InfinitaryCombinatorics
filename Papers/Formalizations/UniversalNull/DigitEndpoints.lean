import Formalizations.UniversalNull.ProfileCounts

/-! Canonical endpoint codes and the threshold represented by one digit. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh
namespace Average
variable {hw : M.IsOmega w} {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}
open YesMetaZFC.SetTheory.Internal
variable (pf : Profile_d pairs w J f) (n : Mesh Z hw)

include Z hw in
theoremₛ endpoints :
    ∃ a b, UnitReal_d pairs w a ∧ UnitReal_d pairs w b ∧
    (∀ m : Mesh Z hw, ent m.val (0 : Mesh Z hw).val a) ∧
    (∀ m : Mesh Z hw, ent m.val m.val b) := by
  let z := (0 : Mesh Z hw).val
  obtainₛ a,fa,ea := ⟪m ∈ w ↦ k ∈ w | k = z⟫ using pairs
  case bound => exact fun _ _ _ h => h.symm ▸ (0 : Mesh Z hw).mem
  obtainₛ b,fb,eb := ⟪m ∈ w ↦ k ∈ w | k = m⟫ using pairs
  have ra (m k : Mesh Z hw) (mk : ent m.val k.val a) : k = 0 := Mesh.ext ((ea _ _).mp mk).2
  have rb (m k : Mesh Z hw) (mk : ent m.val k.val b) : k = m := Mesh.ext ((eb _ _).mp mk).2
  refine ⟨a,b,real_of_bounds Z hw fa ?_ ?_,real_of_bounds Z hw fb ?_ ?_,
    fun m => (ea _ _).mpr ⟨m.mem,rfl⟩,fun m => (eb _ _).mpr ⟨m.mem,rfl⟩⟩
  · intro m k mk
    rw [ra m k mk]
    exact Mesh.nonneg _
  · intro m k n l mk nl
    rw [ra m k mk,zero_mul]
    exact Mesh.nonneg _
  · intro m k mk
    exact (rb m k mk).le
  intro m k n l mk nl
  rw [rb m k mk,rb n l nl,mul_comm m]
  exact mul_le_mul_of_nonneg_right (grows _ Mesh.one_pos).le m.nonneg

variable (M : Structure.{u}) in
set_predicate Exceeds_d / exceeds_m (f n j i) in M :=
  ⟪∃ r k, entry_sat_l(j,r,f) ∧ entry_sat_l(n,k,r) ∧ i ∈ k⟫

theoremₛ exceeds_iff (hj : M.mem j J) :
    Exceeds_d M f n.val j i ↔ M.mem i (term Z pf n hj).val := by
  constructor
  · rintro ⟨r,k,jr,nk,ik⟩
    have eq := (pf j hj).choose_spec.2.2 _ jr
    subst r
    exact (digit_at (voter_real Z pf hj) (n := n) nk).symm ▸ ik
  exact fun h => ⟨_,_,voter_entry Z pf hj,digit_entry (voter_real Z pf hj) n,h⟩

end Average
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
