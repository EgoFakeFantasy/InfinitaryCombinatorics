import Formalizations.UniversalNull.StripPartition
import Formalizations.UniversalNull.SlicePartition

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
open Forest Insertion Samples
open Samples.Disintegration Birth Samples.Average Samples.Mesh
variable (pf : Profile_d pairs w J f)
    (tr : Trials_d pairs w J I H) (ultra : FilterZF.Maximal_d (ℳ := M) I H)

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate SlopeRange_d / slopeRange_m (f F n x D) in M using I₀ :=
  ⟪∃ X i d u a b, slice_sat_l(F,x,D,X) ∧ Formula.satisfies_isCardinalOf_iff(i,X) ∧
    Formula.satisfies_isCardinalOf_iff(d,D) ∧ Average.total_sat_l(D,f,n,u) ∧
    Formula.satisfies_isCardinalMultiplication_iff(a,n,i) ∧
    Formula.satisfies_isCardinalAddition_iff(b,u,d) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(u,a) ∧ Formula.satisfies_cardinalLessOrEqual_iff(a,b)⟫

set_predicate SlopeBase_d / slopeBase_m (f H F n x y) in M using I₀ :=
  ⟪∃ V ∈ H, ∀ D ∈ V, ∀ Y, slice_sat_l(F,y,D,Y) → slopeRange_sat_l(f,F,n,x,Y)⟫
end

include pf in
theoremₛ slope_range (n : Mesh Z hw) (dj : M.MemberSubset D J) (fd : fin D) :
    SlopeRange_d pairs f F n.val x D ↔
      Average.total Z pf n dj fd ≤ n * votes Z hw F x fd ∧
      n * votes Z hw F x fd ≤ Average.total Z pf n dj fd + size Z hw fd := by
  obtain_dep ⟨X,sx⟩ := slice_exists Z F x D
  rw [votes_eq Z hw fd sx]
  let t := Average.total Z pf n dj fd
  let p := size Z hw (slice_fin Z fd sx)
  let d := size Z hw fd
  have hx := size_spec (Z := Z) (hw := hw) (slice_fin Z fd sx)
  have hd := size_spec (Z := Z) (hw := hw) fd
  constructor
  · rintro ⟨U,i,l,u,a,b,su,hi,hl,hu,ha,hb,h⟩
    obtain rfl := slice_unique Z su sx
    have ei := hi.1.eq_of_equinumerous zf pairs hx.1 (hi.2.trans zf pairs (hx.2.symm zf pairs))
    have el := hl.1.eq_of_equinumerous zf pairs hd.1 (hl.2.trans zf pairs (hd.2.symm zf pairs))
    have eu := total_eq Z pf n dj fd hu
    subst i l u
    have ea := Structure.IsCardinalMultiplication.eq zf pairs ha (mul_spec n p)
    have eb := Structure.IsCardinalAddition.eq zf pairs hb (sum_spec t d)
    subst a b
    exact h
  exact fun h => ⟨X,_,_,_,_,_,sx,hx,hd,total_spec Z pf n dj fd,mul_spec n p,sum_spec t d,h⟩

include pf in
theoremₛ slope_on_cell (n k : Mesh Z hw) (dj : M.MemberSubset D J) (fd : fin D)
    (constant : ∀ j, ∀ h : M.mem j D, term Z pf n (dj _ h) = k)
    (sx : Slice_d M F x D X) (band : Band_d pairs n.val k.val D X) :
    SlopeRange_d pairs f F n.val x D := by
  rw [slope_range Z hw pf n dj fd,strip_constant Z hw pf n k dj fd constant,votes_eq Z hw fd sx]
  have h := ((within_iff n k fd (slice_fin Z fd sx) (slice_sub sx)).mp band).2
  rw [mul_comm (size Z hw fd)]
  rwa [add_mul,one_mul] at h

include pf in
theoremₛ slope_union (n : Mesh Z hw)
    (xj : M.MemberSubset X J) (yj : M.MemberSubset Y J) (wj : M.MemberSubset W J)
    (fx : fin X) (fy : fin Y) (fw : fin W) (dis : M.IsDisjoint X Y) (un : M.IsUnionOfTwo W X Y)
    (l : SlopeRange_d pairs f F n.val x X) (r : SlopeRange_d pairs f F n.val x Y) :
    SlopeRange_d pairs f F n.val x W := by
  have u := (slope_range Z hw pf n xj fx).mp l
  have v := (slope_range Z hw pf n yj fy).mp r
  rw [slope_range Z hw pf n wj fw,strip_union Z hw pf n xj yj wj fx fy fw dis un,
    votes_add Z hw F x fx fy fw dis un,size_add fx fy dis un fw,mul_add]
  exact ⟨add_le_add u.1 v.1,le_trans (add_le_add u.2 v.2) (le_of_eq (by ac_rfl))⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
