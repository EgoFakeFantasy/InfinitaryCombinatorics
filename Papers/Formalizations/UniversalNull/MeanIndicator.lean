import Formalizations.UniversalNull.MeanEndpoints
import Formalizations.UniversalNull.TrialRescale
import Formalizations.UniversalNull.MeanOrder

/-! Integrating the truth of an old Boolean event gives the value of
the old probability, including when its original code chose a different
endpoint from its empirical representation. -/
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

variable (hw : M.IsOmega w) (pf : Profile_d pairs w J f)
    (yes : ∀ j, ∀ hj : M.mem j J, Vote_d M F x j → ∀ n : Mesh Z hw, term Z pf n hj = n)
    (no : ∀ j, ∀ hj : M.mem j J, ¬ Vote_d M F x j → ∀ n : Mesh Z hw, term Z pf n hj = 0)
include hw pf yes no

theoremₛ indicator_count (n : Mesh Z hw) (dj : M.MemberSubset D J)
    (fd : fin D) (fx : fin X) (votes : ∀ j, M.mem j X ↔ M.mem j D ∧ Vote_d M F x j) :
    total Z pf n dj fd = size Z hw fx * n := by
  obtain ⟨Y,strip,sz⟩ := total_spec Z pf n dj fd
  apply Eq.symm
  refine mul_eq ⟨X,n.val,Y,size_spec fx,n.self,?_,sz⟩
  intro u
  rw [strip_read Z pf n dj strip u]
  constructor
  · rintro ⟨j,hj,i,hi,key⟩
    by_cases h : Vote_d M F x j
    · exact ⟨j,(votes j).mpr ⟨hj,h⟩,i,(yes j (dj j hj) h n) ▸ hi,key⟩
    exact (Mesh.empty i ((no j (dj j hj) h n) ▸ hi)).elim
  rintro ⟨j,h,i,hi,key⟩
  obtain ⟨hj,v⟩ := (votes j).mp h
  exact ⟨j,hj,i,(yes j (dj j hj) v n).symm ▸ hi,key⟩

theoremₛ mean_indicator (tr : Trials_d pairs w J I H) (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (mr : Mean_d pairs w H f r) (lim : Limit_d pairs w H F x s) : ValueEq_d M r s := by
  have hs := real_limit Z hw tr ultra lim
  apply from_near (mean_real Z hw tr pf mr) hs (1+1 : Mesh Z hw)
  intro n
  obtain ⟨U,uh,first⟩ := mean_estimate Z hw tr pf ultra mr n
  obtain ⟨V,vh,second⟩ := lim.2 _ _ (digit_entry hs n)
  obtain ⟨D,di,du,dv⟩ := common_trial ultra uh vh
  obtain ⟨dj,fd,inh⟩ := tr.1 D di
  obtain ⟨X,votes,cell⟩ := second D dv
  have sub : M.MemberSubset X D := fun j h => ((votes _).mp h).1
  have fx := ZF.finite_subset_l pairs zf fd sub
  have h := first D du dj fd
  rw [indicator_count Z hw pf yes no n dj fd fx votes] at h
  have b := ((within_iff n (digit hs n) fd fx sub).mp (within Z hw n.mem cell)).2
  have g := h.trans (cell_close b)
  have pos := (size_pos (Z := Z) (hw := hw) fd).mpr inh
  constructor
  · apply unscale Z pos
    rw [mul_add,mul_one]
    exact g.1
  apply unscale Z pos
  rw [mul_add,mul_one]
  exact g.2

end Average
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
