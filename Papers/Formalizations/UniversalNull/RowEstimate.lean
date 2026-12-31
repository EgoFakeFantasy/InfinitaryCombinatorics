import Formalizations.UniversalNull.GridEstimate
import Formalizations.UniversalNull.MeanEstimate

/-! A mean may use either of the two valid digit codes at a rational boundary. -/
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
variable (p : Profiles_d pairs w I J G) (n : Mesh Z hw)
    (ei : M.MemberSubset E I) (dj : M.MemberSubset D J) (fe : fin E) (fd : fin D)
variable (pf : Profile_d pairs w I f)
    (tr : Trials_d pairs w J L H)
    (ultra : FilterZF.Maximal_d (ℳ := M) L H)

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate RowEstimate_d / rowEstimate_m (D i f G n) in M using K₀ :=
  ⟪∃ r k g d b a c, entry_sat_l(i,r,f) ∧ entry_sat_l(n,k,r) ∧ entry_sat_l(i,g,G) ∧
    Formula.satisfies_isCardinalOf_iff(d,D) ∧ total_sat_l(D,g,n,b) ∧
    Formula.satisfies_isCardinalMultiplication_iff(a,k,d) ∧
    Formula.satisfies_isCardinalAddition_iff(c,d,d) ∧ withinGap_sat_l(a,b,c)⟫

set_predicate RowMeans_d / rowMeans_m (w I H f G) in M using K₀ :=
  ⟪∀ i ∈ I, ∀ r g, entry_sat_l(i,r,f) → entry_sat_l(i,g,G) →
    ∃ s, mean_sat_l(w,H,g,s) ∧ valueEq_sat_l(r,s)⟫

set_predicate UniformRows_d / uniformRows_m (E n G f H I) bound in M using K₀ :=
  ⟪E ⊆ I → ∃ W ∈ H, ∀ D ∈ W, ∀ i ∈ E, RowEstimate_d(D,i,f,G,n)⟫
end

theoremₛ row_estimate_iff (hi : M.mem i I) :
    RowEstimate_d pairs D i f G n.val ↔
      Near (term Z pf n hi * size Z hw fd) (total Z (row_profile Z p hi) n dj fd)
        (size Z hw fd + size Z hw fd) := by
  constructor
  · rintro ⟨r,k,g,d,b,a,c,ir,nk,ig,dc,tb,ak,cd,gap⟩
    have er := (pf i hi).choose_spec.2.2 r ir
    have eg := (p i hi).choose_spec.2.2 g ig
    subst r g
    have ek := digit_at (voter_real Z pf hi) (n := n) nk
    have eb := total_eq Z (row_profile Z p hi) n dj fd tb
    have sz := size_spec (Z := Z) (hw := hw) fd
    have ed := dc.1.eq_of_equinumerous zf pairs sz.1 (dc.2.trans zf pairs (sz.2.symm zf pairs))
    subst k b d
    have ea := Structure.IsCardinalMultiplication.eq zf pairs ak (mul_spec (term Z pf n hi) (size Z hw fd))
    have ec := Structure.IsCardinalAddition.eq zf pairs cd (sum_spec (size Z hw fd) (size Z hw fd))
    subst a c
    exact (gap_iff Z _ _ _).mp gap
  intro h
  exact ⟨_,_,_,_,_,_,_,voter_entry Z pf hi,digit_entry (voter_real Z pf hi) n,row_entry Z p hi,
    size_spec fd,total_spec Z (row_profile Z p hi) n dj fd,mul_spec _ _,sum_spec _ _,
    (gap_iff Z _ _ _).mpr h⟩

include tr ultra pf p in
theoremₛ row_estimate (means : RowMeans_d pairs w I H f G) (hi : M.mem i I) :
    ∃ W, M.mem W H ∧ ∀ D, M.mem D W → RowEstimate_d pairs D i f G n.val := by
  have pr := row_profile Z p hi
  obtain_dep ⟨s,ms,eq⟩ := means _ hi _ _ (voter_entry Z pf hi) (row_entry Z p hi)
  have close := close_digit (voter_real Z pf hi) (mean_real Z hw tr pr ms) eq n
  obtain_dep ⟨W,wh,test⟩ := mean_estimate Z hw tr pr ultra ms n
  refine ⟨W,wh,?_⟩
  intro D dw
  obtain_dep ⟨dj,fd,_⟩ := tr.1 _ (ultra.1.1 _ wh _ dw)
  apply (row_estimate_iff Z p n dj fd pf hi).mpr
  have h := (close.scale (size Z hw fd)).trans (test D dw dj fd)
  rw [one_mul] at h
  exact h

end Average
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
