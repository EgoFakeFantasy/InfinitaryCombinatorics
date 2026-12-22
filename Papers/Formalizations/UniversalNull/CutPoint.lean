import Formalizations.UniversalNull.CutCompact

/-! Compactness realizes an arbitrary internal upper part of the cut chain that contains the full cut and omits the empty one. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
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
variable (hw : M.IsOmega w) (py : pow P w)

variable (cc : Cuts_d M w P C) (high : M.mem P J)
    (low : ∀ K, (∀ x, ¬ M.mem x K) → ¬ M.mem K J)
    (up : ∀ A B, M.mem A C → M.mem B C → M.MemberSubset A B → M.mem A J → M.mem B J)

include Z cc in
theoremₛ omitted_sets (J : M.Domain) : ∃ I, Omitted_d M P C J I := by
  obtainₛ U,pu := ⟪𝒫(P)⟫
  obtainₛ I,cut := ⟪X ∈ U | (X ∈ C ∧ X ∉ J) ∨ ∃ K ∈ C, K ∈ J ∧ ∀ x, x ∈ X ↔ x ∈ P ∧ x ∉ K⟫
  refine ⟨I,fun X => (cut _).trans ⟨And.right,fun h => ⟨(pu X).mpr ?_,h⟩⟩⟩
  rcases h with ⟨xc,_⟩|⟨K,_,_,r⟩
  · exact ((cc _).mp xc).1.1
  exact fun x h => ((r x).mp h).1

include Z hw py cc high low up in
theoremₛ cut_point : ∃ x, M.mem x P ∧ ∀ K, M.mem K C → (M.mem x K ↔ M.mem K J) := by
  obtain ⟨I,cut⟩ := omitted_sets Z cc J
  have op : ∀ X, M.mem X I → Open_d M w P X := by
    intro X h
    rcases (cut _).mp h with ⟨xc,_⟩ | ⟨K,kc,_,comp⟩
    · exact open_of_clopen ((cc _).mp xc).1
    exact open_of_clopen (clopen_diff Z hw (full hw P) ((cc _).mp kc).1 comp)
  apply Classical.byContradiction
  intro bad
  have cover : ∀ x, M.mem x P → ∃ X, M.mem X I ∧ M.mem x X := by
    intro x xp
    apply Classical.byContradiction
    intro miss
    refine bad ⟨x,xp,fun K kc => ⟨fun xk => Classical.byContradiction fun nk =>
      miss ⟨K,(cut _).mpr (.inl ⟨kc,nk⟩),xk⟩,?_⟩⟩
    intro kj
    obtainₛ X,comp := ⟪u ∈ P | u ∉ K⟫
    exact Classical.byContradiction fun out =>
      miss ⟨X,(cut _).mpr (.inr ⟨K,kc,kj,comp⟩),(comp _).mpr ⟨xp,out⟩⟩
  obtain ⟨F,fin,sub,hit⟩ := compact Z hw py op cover
  obtain ⟨A,ac,no,B,bc,yes,rem⟩ := survives Z hw cc high low cut fin sub
  apply no
  apply up B A bc ac _ yes
  intro x xb
  obtain ⟨X,xf,xx⟩ := hit x (((cc B).mp bc).1.1 x xb)
  exact Classical.byContradiction fun n => rem x xb n X xf xx

end InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
