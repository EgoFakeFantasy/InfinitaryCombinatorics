import Formalizations.UniversalNull.ProfileMean

/-! Equality to one mesh unit between the digit of the mean and
the mean of the digits. Only the upper bound needs maximality. -/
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

theoremₛ upper_test (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    {n k : Mesh Z hw} (h : Largest_d pairs w H f n.val k.val) :
    ∃ W, M.mem W H ∧ ∀ D, M.mem D W → ∀ (dj : M.MemberSubset D J) (fd : fin D),
      total Z pf n dj fd ≤ (k+1)*size Z hw fd := by
  rcases ((bound_index n k).mp h.1.1).eq_or_lt with rfl|kn
  · refine ⟨I,tr.2.1.2.1,?_⟩
    intro D _ dj fd
    rw [mul_comm]
    exact le_trans (total_le Z pf _ dj fd)
      (mul_le_mul_of_nonneg_left (grows _ Mesh.one_pos).le (Mesh.nonneg _))
  have miss : ∃ m, M.mem m w ∧ ¬ ∃ W, M.mem W H ∧
      ∀ D, M.mem D W → Scaled_d pairs f n.val (k+1).val m D := by
    apply Classical.byContradiction
    intro no
    apply (grows k Mesh.one_pos).not_ge
    apply (bound_index _ _).mp
    refine h.2 _ ⟨(bound_index _ _).mpr (step.mp kn),?_⟩
    exact fun m hm => Classical.byContradiction (fun bad => no ⟨m,hm,bad⟩)
  obtain ⟨b,hb,no⟩ := miss
  let m : Mesh Z hw := ⟨b,hb⟩
  let N := n.val
  let K := (k+1).val
  obtainₛ P,pow := ⟪𝒫(I)⟫
  obtainₛ U,cut := ⟪D ∈ I | scaled_sat_l(f,N,K,b,D)⟫ using pairs
  obtainₛ W,comp := ⟪D ∈ I | D ∉ U⟫
  have ui : M.MemberSubset U I := fun D h => ((cut D).mp h).1
  have wh := (FilterZF.maximal_decides_d kp pow ultra ui comp).resolve_left
    (fun h => no ⟨U,h,fun D hd => ((cut D).mp hd).2⟩)
  refine ⟨W,wh,?_⟩
  intro D dw dj fd
  obtain ⟨di,du⟩ := (comp D).mp dw
  apply le_of_not_gt
  intro l
  apply du
  refine (cut D).mpr ⟨di,(scaled_iff Z pf n (k+1) m dj fd).mpr ?_⟩
  rw [mul_right_comm,mul_comm n]
  exact le_trans (mul_le_mul_of_nonneg_right l.le m.nonneg) (total_cross Z pf n m dj fd)

theoremₛ mean_estimate (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (mr : Mean_d pairs w H f r) (n : Mesh Z hw) :
    ∃ W, M.mem W H ∧ ∀ D, M.mem D W → ∀ (dj : M.MemberSubset D J) (fd : fin D),
      Near (digit (mean_real Z hw tr pf mr) n*size Z hw fd) (total Z pf n dj fd) (size Z hw fd) := by
  let hr := mean_real Z hw tr pf mr
  let k := digit hr n
  have h := mr.2 _ _ (digit_entry hr n)
  obtain ⟨U,uh,upper⟩ := upper_test Z hw tr pf ultra (n := n) (k := k) h
  obtain ⟨V,vh,lower⟩ := h.1.2 n.val n.mem
  obtain ⟨W,wh,wu,wv⟩ := tr.2.1.2.2.2 U V uh vh
  refine ⟨W,wh,?_⟩
  intro D dw dj fd
  have b := upper D (wu D dw) dj fd
  rw [add_mul,one_mul] at b
  refine ⟨?_,b⟩
  rcases n.nonneg.eq_or_lt with en|pos
  · have e : k = 0 := le_antisymm (le_trans (digit_le hr n) en.ge) k.nonneg
    change k*size Z hw fd ≤ _
    rw [e,zero_mul]
    exact Mesh.nonneg _
  have a := (scaled_iff Z pf n k n dj fd).mp (lower D (wv D dw))
  rw [mul_right_comm,mul_comm n] at a
  exact le_of_mul_le_mul_right a pos

end Average
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
