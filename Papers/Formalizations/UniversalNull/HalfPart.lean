import Formalizations.UniversalNull.HalfTest

/-! If a union passes the upper half test, one child passes at
every precision. Thus strict majorities combine across two children. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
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
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}
variable {A₀ B₀ A₁ B₁ R₀ R₁ U₀ U₁ V₀ V₁ X₀ X₁ Y₀ Y₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)

theoremₛ parts_inter (part : TwoParts_d M U A B) (sub : M.MemberSubset X U)
    (left : ∀ x, M.mem x C ↔ M.mem x X ∧ M.mem x A)
    (right : ∀ x, M.mem x D ↔ M.mem x X ∧ M.mem x B) :
    TwoParts_d M X C D := by
  refine ⟨?_,fun x c d => part.2 x ((left x).mp c).2 ((right x).mp d).2⟩
  intro x
  rw [left x,right x]
  exact ⟨fun h => ((part.1 x).mp (sub x h)).imp (And.intro h) (And.intro h),
    fun h => h.elim And.left And.left⟩

include hw py
theoremₛ half_at_part (part : TwoParts_d M U A B) (ca : Clopen_d M w P A)
    (cb : Clopen_d M w P B) (small : HalfAt_d pairs w P U s i) :
    HalfAt_d pairs w P A s i ∨ HalfAt_d pairs w P B s i := by
  obtain_dep ⟨V,X,Y,err,cx,cy,xy,fit,cov⟩ := small
  obtainₛ X₀,xa := ⟪x ∈ X | x ∈ A⟫
  obtainₛ X₁,xb := ⟪x ∈ X | x ∈ B⟫
  obtainₛ Y₀,ya := ⟪x ∈ Y | x ∈ A⟫
  obtainₛ Y₁,yb := ⟪x ∈ Y | x ∈ B⟫
  have px := parts_inter part (fun x h => (xy.1 x).mpr (.inl h)) xa xb
  have py' := parts_inter part (fun x h => (xy.1 x).mpr (.inr h)) ya yb
  have pa := parts_inter xy (fun x h => (part.1 x).mpr (.inl h))
    (fun x => (xa x).trans and_comm) (fun x => (ya x).trans and_comm)
  have pb := parts_inter xy (fun x h => (part.1 x).mpr (.inr h))
    (fun x => (xb x).trans and_comm) (fun x => (yb x).trans and_comm)
  have ax := clopen_inter Z hw cx ca xa
  have ay := clopen_inter Z hw cy ca ya
  have bx := clopen_inter Z hw cx cb xb
  have by' := clopen_inter Z hw cy cb yb
  exact (fits_part Z hw py px py' ax bx ay by' fit).imp
    (fun f => ⟨V,X₀,Y₀,err,ax,ay,pa,f,fun x hx ha no =>
      (xa x).mpr ⟨cov x hx ((part.1 x).mpr (.inl ha)) no,ha⟩⟩)
    (fun f => ⟨V,X₁,Y₁,err,bx,by',pb,f,fun x hx hb no =>
      (xb x).mpr ⟨cov x hx ((part.1 x).mpr (.inr hb)) no,hb⟩⟩)

theoremₛ half_part (part : TwoParts_d M U A B) (ca : Clopen_d M w P A)
    (cb : Clopen_d M w P B) (small : AtMostHalf_d pairs w P U s) :
    AtMostHalf_d pairs w P A s ∨ AtMostHalf_d pairs w P B s := by
  by_cases ha : AtMostHalf_d pairs w P A s
  · exact .inl ha
  right
  intro i hi
  apply Classical.byContradiction
  intro no
  apply ha
  intro j hj
  obtain_dep ⟨l,hl,il,jl⟩ := join_nat Z hw hi hj
  rcases half_at_part Z hw py part ca cb (small l hl) with a|b
  · exact half_at_weaken Z a jl
  exact (no (half_at_weaken Z b il)).elim

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
