import Formalizations.UniversalNull.SmallColumns

/-! A positive packed event gives a positive horizontal condition excluding all nearly full rectangles in its complement at a single internal scale. -/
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
local_alias "plus" => M.IsOrdinalAddition pairs
variable {x₀ x₁ y₀ y₁ z₀ z₁ : M.Domain}

include hw py

theoremₛ small_from_columns (split : BitSplit_d pairs w f g)
    (kp' : M.MemberSubset K P) (miss : ∀ z, M.mem z K → ¬ M.mem z U)
    (hr : M.mem r w) (kr : M.mem k r)
    (book : ∀ X, M.mem X H ↔ NearlyFull_d pairs w P r X)
    (base : RectBase_d M w P f g U H B)
    (comp : ∀ x, M.mem x D ↔ M.mem x P ∧ ¬ M.mem x B)
    (null : Null_d pairs w P D) :
    ∃ W, Error_d pairs w P k W ∧ M.MemberSubset K W := by
  obtain_dep ⟨C,⟨cc,E,cut,tiny⟩,cb⟩ := conull_clopen Z hw py (rect_base_open base) comp null hr
  obtain_dep ⟨n,hn,dec,atWord⟩ := uniform_base Z hw py base cc cb
  obtain_dep ⟨m,nr,_⟩ := ZF.ordinalAddition_existsUnique zf pairs n ((hw.isOrdinal kp).mem hr)
  obtain_dep ⟨V,cv,sm,cover⟩ := sum_columns Z hw py (f := f) (K := K) hn hr nr dec (by
    intro a ha
    obtain_dep ⟨A,X,hX,rect,inside⟩ := atWord a ha
    exact one_small_column Z hw py split hn hr nr kp' miss rect inside ((book X).mp hX))
  obtain_dep ⟨Y,pre⟩ := bit_pull Z w P f E
  have ce := clopen_diff Z hw (full hw P) cc cut
  have cy := bit_clopen Z hw py split.1.1 pre ce
  have sy := (bit_tiny Z hw py split.1 hr pre ce).mp tiny
  obtain_dep ⟨W,err,un⟩ := error_add Z hw py hr kr
    ⟨open_of_clopen cy,light Z P sy⟩ ⟨open_of_clopen cv,light Z P sm⟩
  refine ⟨W,err,?_⟩
  intro z hz
  obtain_dep ⟨x,b⟩ := bit_read Z split.1.1 z
  apply (un z).mpr
  by_cases hx : M.mem x C
  · exact .inr (cover z hz x b hx)
  exact .inl ((pre z).mpr ⟨kp' z hz,x,(cut x).mpr ⟨(py x).mpr b.1,hx⟩,b⟩)

theoremₛ positive_base (split : BitSplit_d pairs w f g)
    (kp' : M.MemberSubset K P) (pos : ¬ Null_d pairs w P K)
    (miss : ∀ z, M.mem z K → ¬ M.mem z U) :
    ∃ r H B D, M.mem r w ∧ (∀ X, M.mem X H ↔ NearlyFull_d pairs w P r X) ∧
      RectBase_d M w P f g U H B ∧
      (∀ x, M.mem x D ↔ M.mem x P ∧ ¬ M.mem x B) ∧ ¬ Null_d pairs w P D := by
  apply Classical.byContradiction
  intro no
  refine pos ⟨kp',?_⟩
  intro k hk
  obtain_dep ⟨r,sr,hr⟩ := hw.1.2 k hk
  obtain_dep ⟨H,book⟩ := nearly_full_book Z w P r
  obtain_dep ⟨B,base⟩ := rect_base Z w P f g U H
  obtainₛ D,cut := ⟪x ∈ P | x ∉ B⟫
  have small : Null_d pairs w P D :=
    Classical.byContradiction fun e => no ⟨r,H,B,D,hr,book,base,cut,e⟩
  obtain_dep ⟨W,err,sub⟩ := small_from_columns Z hw py split kp' miss hr sr.predecessor_mem
    book base cut small
  exact ⟨W,err.1,err.2,sub⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
