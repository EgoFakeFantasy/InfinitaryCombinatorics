import Formalizations.UniversalNull.ProfileIntegral

/-! Exact endpoint codes for constant zero and one, as required in
the existing probability interface. -/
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
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh
namespace Average
variable {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}
variable (hw : M.IsOmega w) (tr : Trials_d pairs w J I H) (pf : Profile_d pairs w J f)
include hw tr pf

theoremₛ mean_zero (mr : Mean_d pairs w H f r)
    (zeros : ∀ j, ∀ hj : M.mem j J, ∀ n : Mesh Z hw, term Z pf n hj = 0)
    (nk : ent n k r) : ∀ i, ¬ M.mem i k := by
  let a : Mesh Z hw := ⟨n,mr.1.input_mem_of_pairMember nk⟩
  let b : Mesh Z hw := ⟨k,mr.1.output_mem_of_pairMember nk⟩
  have bz : b ≤ 0 := by
    apply remove_error a
    intro m
    obtain ⟨W,wh,ok⟩ := (mr.2 n k nk).1.2 _ m.mem
    obtain ⟨D,dw⟩ := tr.2.2 W wh
    obtain ⟨dj,fd,inh⟩ := tr.1 D (tr.2.1.1 W wh D dw)
    have pos := (size_pos (Z := Z) (hw := hw) fd).mpr inh
    have z := sum_bound Z pf pf pf pf m 1 m 0 0 m 0 m 0 0 dj fd (by
      intro j hj
      rw [zeros j hj m]
      simp only [zero_mul,zero_add,le_refl])
    simp only [mul_one,mul_zero,add_zero] at z
    have h := (scaled_iff Z pf a b m dj fd).mp (ok D dw)
    rw [le_antisymm z (Mesh.nonneg _),zero_add] at h
    rw [zero_mul,zero_add]
    exact le_of_mul_le_mul_right h pos
  exact fun i hi => Mesh.empty i (part_le bz i hi)

theoremₛ mean_one (mr : Mean_d pairs w H f r)
    (ones : ∀ j, ∀ hj : M.mem j J, ∀ n : Mesh Z hw, term Z pf n hj = n)
    (nk : ent n k r) : k = n := by
  let a : Mesh Z hw := ⟨n,mr.1.input_mem_of_pairMember nk⟩
  let b : Mesh Z hw := ⟨k,mr.1.output_mem_of_pairMember nk⟩
  have h := mr.2 n k nk
  suffices e : b = a from congrArg Mesh.val e
  apply le_antisymm ((bound_index a b).mp h.1.1)
  apply (bound_index b a).mp
  refine h.2 n ⟨.inr rfl,?_⟩
  intro i hi
  let m : Mesh Z hw := ⟨i,hi⟩
  refine ⟨I,tr.2.1.2.1,?_⟩
  intro D di
  obtain ⟨dj,fd,_⟩ := tr.1 D di
  have z := sum_bound Z pf pf pf pf m 0 m 0 m m 1 m 0 0 dj fd (by
    intro j hj
    rw [ones j hj m]
    simp only [mul_zero,mul_one,zero_add,add_zero,le_refl])
  simp only [mul_one,mul_zero,zero_add,add_zero] at z
  apply (scaled_iff Z pf a a m dj fd).mpr
  rw [mul_assoc,mul_comm m]
  exact mul_le_mul_of_nonneg_left
    (le_trans z (le_add_of_nonneg_right (Mesh.nonneg _))) a.nonneg

end Average
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
