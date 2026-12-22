import Formalizations.UniversalNull.ThresholdMean
import Formalizations.UniversalNull.SectionIteration

/-! Represent the mass of a single Boolean event by the mean of its indicator on the given panel. -/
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

include hw in
theoremₛ vote_amplitude (J F x : M.Domain) (hb : UnitReal_d pairs w b) :
    ∃ f, ∃ pf : Profile_d pairs w J f,
      (∀ j, ∀ hj : M.mem j J, Samples.Vote_d M F x j → ∀ n : Mesh Z hw, term Z pf n hj = digit hb n) ∧
      ∀ j, ∀ hj : M.mem j J, ¬ Samples.Vote_d M F x j → ∀ n : Mesh Z hw, term Z pf n hj = 0 := by
  obtain_dep ⟨a,_,ha,_,zero,_⟩ := endpoints Z (hw := hw)
  obtainₛ P,space := ⟪w ⟶ w⟫ using pairs
  obtainₛ f,ff,rd := ⟪j ∈ J ↦ r ∈ P |
    (Samples.vote_sat_l(F,x,j) ∧ r = b) ∨ (¬ Samples.vote_sat_l(F,x,j) ∧ r = a)⟫ using pairs
  case total =>
    intro j _
    by_cases yes : Samples.Vote_d M F x j
    · exact ⟨b,.inl ⟨yes,rfl⟩⟩
    exact ⟨a,.inr ⟨yes,rfl⟩⟩
  case unique =>
    rintro _ _ _ _ (⟨p,rfl⟩|⟨p,rfl⟩) (⟨h,rfl⟩|⟨h,rfl⟩)
    · rfl
    · exact (h p).elim
    · exact (p h).elim
    · rfl
  case bound =>
    rintro _ _ _ (⟨_,rfl⟩|⟨_,rfl⟩)
    · exact (space _).mpr hb.1
    exact (space _).mpr ha.1
  have pf : Profile_d pairs w J f := by
    intro j hj
    obtain ⟨r,_,jr⟩ := ff.2.2 _ hj
    refine ⟨r,jr,?_,fun _ js => ff.1.2 _ _ _ js jr⟩
    rcases ((rd _ _).mp jr).2 with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact hb
    exact ha
  refine ⟨f,pf,?_,?_⟩
  · intro j hj yes n
    have eq := ff.1.2 _ _ _ ((rd _ b).mpr ⟨hj,.inl ⟨yes,rfl⟩⟩) (voter_entry Z pf hj)
    exact Mesh.ext (digit_at (n := n) (voter_real Z pf hj) (eq ▸ digit_entry hb n))
  intro j hj no n
  have eq := ff.1.2 _ _ _ ((rd _ a).mpr ⟨hj,.inr ⟨no,rfl⟩⟩) (voter_entry Z pf hj)
  exact Mesh.ext (digit_at (n := n) (voter_real Z pf hj) (eq ▸ zero n))

include hw in
theoremₛ vote_indicator (J F x : M.Domain) :
    ∃ f, ∃ pf : Profile_d pairs w J f,
      (∀ j, ∀ hj : M.mem j J, Samples.Vote_d M F x j → ∀ n : Mesh Z hw, term Z pf n hj = n) ∧
      ∀ j, ∀ hj : M.mem j J, ¬ Samples.Vote_d M F x j → ∀ n : Mesh Z hw, term Z pf n hj = 0 := by
  obtain_dep ⟨_,b,_,hb,_,one⟩ := endpoints Z (hw := hw)
  obtain_dep ⟨f,pf,yes,no⟩ := vote_amplitude Z hw J F x hb
  exact ⟨f,pf,fun j hj v n => (yes j hj v n).trans (Mesh.ext (digit_at (n := n) hb (one n))),no⟩

include hw tr ultra in
theoremₛ vote_mean (lim : Limit_d pairs w H F x s) :
    ∃ f t, ∃ pf : Profile_d pairs w J f, Mean_d pairs w H f t ∧ ValueEq_d M t s ∧
      (∀ j, ∀ hj : M.mem j J, Samples.Vote_d M F x j → ∀ n : Mesh Z hw, term Z pf n hj = n) ∧
      ∀ j, ∀ hj : M.mem j J, ¬ Samples.Vote_d M F x j → ∀ n : Mesh Z hw, term Z pf n hj = 0 := by
  obtain_dep ⟨f,pf,yes,no⟩ := vote_indicator Z hw J F x
  obtain_dep ⟨t,mt⟩ := mean_exists Z hw tr pf
  exact ⟨f,t,pf,mt,mean_indicator Z hw pf yes no tr ultra mt lim,yes,no⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
