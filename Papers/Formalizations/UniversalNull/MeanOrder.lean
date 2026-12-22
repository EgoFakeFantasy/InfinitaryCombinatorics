import Formalizations.UniversalNull.MeanEstimate

/-! The mean preserves pointwise order and real equality. -/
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

theoremₛ total_transfer {hw : M.IsOmega w} (pf : Profile_d pairs w J f) (pg : Profile_d pairs w J g)
    (n c : Mesh Z hw) (dj : M.MemberSubset D J) (fd : fin D)
    (le : ∀ a, ∀ ha : M.mem a J, term Z pf n ha ≤ term Z pg n ha + c) :
    total Z pf n dj fd ≤ total Z pg n dj fd + size Z hw fd * c := by
  have h := sum_bound Z pf pf pg pg n 1 n 0 0 n 1 n 0 c dj fd (by
    intro a ha
    simpa only [mul_one,mul_zero,add_zero] using le a ha)
  simpa only [mul_one,mul_zero,add_zero] using h

theoremₛ unscale {hw : M.IsOmega w} {a b c d : Mesh Z hw}
    (hd : 0 < d) (le : a*d ≤ b*d + d*c) : a ≤ b+c := by
  apply le_of_mul_le_mul_right _ hd
  rw [add_mul,mul_comm c d]
  exact le

variable (hw : M.IsOmega w) (tr : Trials_d pairs w J I H)
    (ultra : FilterZF.Maximal_d (ℳ := M) I H)
include hw tr ultra

theoremₛ mean_le (pf : Profile_d pairs w J f) (pg : Profile_d pairs w J g)
    (mr : Mean_d pairs w H f r) (ms : Mean_d pairs w H g s)
    (le : ∀ a, ∀ ha : M.mem a J, ValueLE_d M (atVoter Z pf ha) (atVoter Z pg ha)) :
    ValueLE_d M r s := by
  apply from_error (mean_real Z hw tr pf mr) (mean_real Z hw tr pg ms) (1+1+1 : Mesh Z hw)
  intro n
  obtain ⟨U,uh,first⟩ := mean_estimate Z hw tr pf ultra mr n
  obtain ⟨V,vh,last⟩ := mean_estimate Z hw tr pg ultra ms n
  obtain ⟨D,di,du,dv⟩ := common_trial ultra uh vh
  obtain ⟨dj,fd,inh⟩ := tr.1 D di
  have mid := total_transfer Z pf pg n 1 dj fd (fun a ha =>
    (value_le (voter_real Z pf ha) (voter_real Z pg ha)).mp (le a ha) n)
  have l := (first D du dj fd).1
  have h := (last D dv dj fd).2
  apply unscale Z ((size_pos (Z := Z) (hw := hw) fd).mpr inh)
  rw [mul_add,mul_add,mul_one,← add_assoc,← add_assoc]
  rw [mul_one] at mid
  exact le_trans l (add_le_add_left (le_trans mid (add_le_add_left h _)) _)

theoremₛ mean_eq (pf : Profile_d pairs w J f) (pg : Profile_d pairs w J g)
    (mr : Mean_d pairs w H f r) (ms : Mean_d pairs w H g s)
    (eq : ∀ a, ∀ ha : M.mem a J, ValueEq_d M (atVoter Z pf ha) (atVoter Z pg ha)) :
    ValueEq_d M r s :=
  ⟨mean_le Z hw tr ultra pf pg mr ms (fun a ha => (eq a ha).1),
   mean_le Z hw tr ultra pg pf ms mr (fun a ha => (eq a ha).2)⟩

theoremₛ mean_constant (pf : Profile_d pairs w J f) (mr : Mean_d pairs w H f r)
    (hs : UnitReal_d pairs w s) (eq : ∀ a, M.mem a J → ent a s f) : ValueEq_d M r s := by
  have hr := mean_real Z hw tr pf mr
  apply from_near hr hs (1 : Mesh Z hw)
  intro n
  obtain ⟨U,uh,first⟩ := mean_estimate Z hw tr pf ultra mr n
  obtain ⟨D,du⟩ := ultra.2.1 U uh
  obtain ⟨dj,fd,inh⟩ := tr.1 D (ultra.1.1 U uh D du)
  have a := first D du dj fd
  let k := digit hs n
  have te (j : M.Domain) (hj : M.mem j J) : term Z pf n hj = k := by
    have e : s = atVoter Z pf hj := (pf j hj).choose_spec.2.2 _ (eq j hj)
    exact Mesh.ext (digit_at (voter_real Z pf hj) (n := n)
      (show ent n.val k.val (atVoter Z pf hj) from e ▸ digit_entry hs n))
  have b := sum_bound Z pf pf pf pf n 1 n 0 0 n 0 n 0 k dj fd
    (fun j hj => by rw [te j hj]; simp only [mul_one,mul_zero,zero_add,add_zero,le_refl])
  have c := sum_bound Z pf pf pf pf n 0 n 0 k n 1 n 0 0 dj fd
    (fun j hj => by rw [te j hj]; simp only [mul_one,mul_zero,zero_add,add_zero,le_refl])
  simp only [mul_one,mul_zero,zero_add,add_zero] at b c
  rw [le_antisymm b c,mul_comm _ k] at a
  have pos := (size_pos (Z := Z) (hw := hw) fd).mpr inh
  exact ⟨unscale Z pos (by rw [mul_one]; exact a.1),unscale Z pos (by rw [mul_one]; exact a.2)⟩

end Average
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
