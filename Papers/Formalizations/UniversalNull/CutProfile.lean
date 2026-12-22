import Formalizations.UniversalNull.VoteIndicator
import Formalizations.UniversalNull.ChargeMean
import Formalizations.UniversalNull.VoterPrice

/-! Restrict a bounded profile to voters accepting a Boolean event. All restricted means can be chosen in the ground model. -/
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
open Forest Insertion Samples.Disintegration RandomInput
variable (tr : Trials_d pairs w J I H) (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (pf : Profile_d pairs w J f) (pg : Profile_d pairs w J g) (ph : Profile_d pairs w J h)
variable (alg : Cba_d pairs B S z) (pan : Panel_d pairs B S z J F)
local_alias "votes" => Samples.Vote_d M F

section
variable (Λ : kpair_convention_l.Interpretation M)
set_predicate CutProfile_d / cutProfile_m (w J F f x g) in M using Λ :=
  ⟪profile_sat_l(w,J,g) ∧ ∀ j ∈ J, ∀ s, entry_sat_l(j,s,g) →
    (Samples.vote_sat_l(F,x,j) → entry_sat_l(j,s,f)) ∧
    (¬ Samples.vote_sat_l(F,x,j) → ¬ nonzeroValue_sat_l(s))⟫

set_predicate CutMean_d / cutMean_m (r x f H F J w) bound in M using Λ :=
  ⟪∃ g, CutProfile_d(w,J,F,f,x,g) ∧ mean_sat_l(w,H,g,r)⟫
end

include hw pf in
theoremₛ restrict_votes (F x : M.Domain) : ∃ g, CutProfile_d pairs w J F f x g := by
  obtain_dep ⟨a,_,ha,_,zero,_⟩ := endpoints Z (hw := hw)
  obtainₛ P,space := ⟪w ⟶ w⟫ using pairs
  obtainₛ g,fg,read := ⟪j ∈ J ↦ s ∈ P |
    (Samples.vote_sat_l(F,x,j) ∧ entry_sat_l(j,s,f)) ∨ (¬ Samples.vote_sat_l(F,x,j) ∧ s = a)⟫ using pairs
  case total =>
    intro j hj
    by_cases yes : Samples.Vote_d M F x j
    · exact ⟨_,.inl ⟨yes,voter_entry Z pf hj⟩⟩
    exact ⟨a,.inr ⟨yes,rfl⟩⟩
  case unique =>
    rintro j hj _ _ (⟨p,b⟩|⟨p,rfl⟩) (⟨h,c⟩|⟨h,rfl⟩)
    · exact ((pf j hj).choose_spec.2.2 _ b).trans ((pf j hj).choose_spec.2.2 _ c).symm
    · exact (h p).elim
    · exact (p h).elim
    · rfl
  case bound =>
    rintro j r hj (⟨_,jr⟩|⟨_,rfl⟩)
    · rw [(pf j hj).choose_spec.2.2 r jr]
      exact (space _).mpr (voter_real Z pf hj).1
    exact (space _).mpr ha.1
  refine ⟨g,?_,?_⟩
  · intro j hj
    obtain_dep ⟨r,_,jr⟩ := fg.2.2 _ hj
    refine ⟨r,jr,?_,fun _ js => fg.1.2 _ _ _ js jr⟩
    rcases ((read j r).mp jr).2 with ⟨_,b⟩|⟨_,rfl⟩
    · rw [(pf j hj).choose_spec.2.2 r b]
      exact voter_real Z pf hj
    exact ha
  intro j hj s js
  rcases ((read _ _).mp js).2 with ⟨p,b⟩|⟨p,rfl⟩
  · exact ⟨fun _ => b,fun no => (no p).elim⟩
  refine ⟨fun yes => (p yes).elim,?_⟩
  rintro _ ⟨n,k,nk,i,ik⟩
  have eq := ha.1.1.2 _ _ _ nk (zero ⟨n,ha.1.input_mem_of_pairMember nk⟩)
  exact Mesh.empty i (show M.mem i (0 : Mesh Z hw).val from eq ▸ ik)

include hw pf tr in
theoremₛ cut_means (B F : M.Domain) : ∃ P h, fn h B P ∧
    ∀ x r, ent x r h → CutMean_d pairs r x f H F J w := by
  obtainₛ P,space := ⟪w ⟶ w⟫ using pairs
  let ρ := (((((Definable.nilEnv w).push w).push J).push F).push H).push f
  let φ : BinarySchema 5 := {code := closedₛ[cutMean_m_freeClosed] cutMean_m}
  have read x r : φ.denote ρ x r ↔ CutMean_d pairs r x f H F J w :=
    readₛ cutMean_sat_l pairs Z.1 ((ρ.push x).push r)
  obtain_dep ⟨h,fh,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := B) (Y := P) (by
    intro x _
    obtain_dep ⟨g,row⟩ := restrict_votes Z hw pf F x
    obtain_dep ⟨r,mr⟩ := mean_exists Z hw tr row.1
    exact ⟨r,(space _).mpr mr.1,(read x r).mpr ⟨g,row,mr⟩⟩)
  exact ⟨P,h,fh,fun x r xr => (read _ _).mp (law _ _ xr)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
