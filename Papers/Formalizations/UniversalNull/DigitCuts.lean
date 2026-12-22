import Formalizations.UniversalNull.VoterColumn
import Formalizations.UniversalNull.ThresholdMean

/-! The threshold of a digit is a Boolean event. Only order and binary meets are needed to recognize it after forcing. -/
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
open Samples Samples.Pricing Samples.Average Samples.Mesh Birth BooleanZF
variable {α₀ β₀ γ₀ β₁ α₁ τ₀ τ₁ χ φ Ω : M.Domain}
variable (alg : Cba_d pairs B S z) (tab : Pricing.Table_d M w A B T)
    (hx : M.mem x A) (n : Mesh Z hw)

variable (M : Structure.{u}) in
set_predicate SeparateMarks_d / separateMarks_m (w B S z T x) in M :=
  ⟪∀ n ∈ w, ∀ k ∈ w, ∀ l ∈ w, ∀ Y ∈ B, ∀ W ∈ B,
    mark_sat_l(T,x,n,k,Y) → mark_sat_l(T,x,n,l,W) →
      ∀ d ∈ B, entry_sat_l(d,Y,S) → entry_sat_l(d,W,S) →
        ¬ Formula.satisfies_extensionalEq_iff_eq(d,z) → Formula.satisfies_extensionalEq_iff_eq(k,l)⟫

section
variable (Λ : kpair_convention_l.Interpretation M)
set_predicate DigitCuts_d / digitCuts_m (w B S z T x n V) in M using Λ :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(V,n,B) ∧
    ∀ i v, entry_sat_l(i,v,V) → ∀ k ∈ w, ∀ Y ∈ B, mark_sat_l(T,x,n,k,Y) →
      (i ∈ k → entry_sat_l(Y,v,S)) ∧ (i ∉ k → BooleanZF.meet_sat_d(B,S,Y,v,z))⟫

set_predicate CutJoin_d / cutJoin_m (B S w T x n i v) in M using Λ :=
  ⟪∃ U, (∀ Y, Y ∈ U ↔ Y ∈ B ∧ ∃ k ∈ w, i ∈ k ∧ mark_sat_l(T,x,n,k,Y)) ∧
    BooleanZF.bsup_sat_l(B,S,U,v)⟫
end

include alg in
theoremₛ digit_cuts (apart : SeparateMarks_d M w B S z T x) :
    ∃ V, DigitCuts_d pairs w B S z T x n.val V := by
  let N := n.val
  obtainₛ V,fv,read := ⟪i ∈ N ↦ v ∈ B | cutJoin_sat_l(B,S,w,T,x,N,i,v)⟫ using pairs
  case total =>
    intro i _
    obtainₛ U,cut := ⟪Y ∈ B | ∃ k ∈ w, i ∈ k ∧ mark_sat_l(T,x,N,k,Y)⟫
    obtain_dep ⟨v,sup⟩ := alg.sup U (fun _ h => ((cut _).mp h).1)
    exact ⟨v,U,cut,sup⟩
  case unique =>
    rintro i _ v u ⟨X,cx,sx⟩ ⟨Y,cy,sy⟩
    have eq := Z.1.eq_of_same_members X Y (fun t => (cx t).trans (cy t).symm)
    subst Y
    exact alg.order.antisymm _ _ sx.1 sy.1 (sx.2.2 _ sy.1 sy.2.1) (sy.2.2 _ sx.1 sx.2.1)
  case bound =>
    rintro i v _ ⟨_,_,sup⟩
    exact sup.1
  refine ⟨V,fv,?_⟩
  intro i v iv k hk Y hy mark
  obtain_dep ⟨_,U,cut,sup⟩ := (read i v).mp iv
  refine ⟨fun ik => sup.2.1 _ ((cut _).mpr ⟨hy,k,hk,ik,mark⟩),?_⟩
  intro no
  obtain_dep ⟨c,neg⟩ := alg.imp _ _ hy alg.bot_mem
  have vc : ent v c S := by
    apply sup.2.2 _ neg.1
    intro W wu
    obtain_dep ⟨hb,l,hl,il,wl⟩ := (cut W).mp wu
    apply (neg.2 W hb).mpr
    intro d meet
    obtain ⟨dw,dy⟩ := meet_bounds_d pairs alg.order meet
    have eq : d = z := Classical.byContradiction (fun nz =>
      no ((apart _ n.mem _ hk _ hl _ hy _ hb mark wl _ meet.1 dy dw nz).symm ▸ il))
    rw [eq]
    exact alg.order.refl z alg.bot_mem
  obtain_dep ⟨d,meet⟩ := alg.meet _ _ hy sup.1
  obtain ⟨dy,dv⟩ := meet_bounds_d pairs alg.order meet
  have eq := alg.toBoolean_d.disjoint_l pairs hy meet.1 neg dy
    (alg.order.trans _ _ _ meet.1 sup.1 neg.1 dv vc)
  exact eq ▸ meet

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
