import Formalizations.UniversalNull.HistorySystem

/-! Begin at the prescribed state, ignoring indices before it. At an active successor the new name agrees with every earlier choice by composition. -/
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
variable {θ θ₀ θ₁ u₂ v₀ v₁ v₂ f₀ f₁ F₀ F₁ D₀ D₁ O₀ O₁ R₀ R₁ S₀ S₁ : M.Domain}
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (chain : StateChain_d pairs w θ E A)
local_alias "vertex" => chain.2.2.2.1
local_alias "links" => chain.2.2.2.2.1
local_alias "rows" => chain.2.1
local_alias "edges" => chain.2.2.1
variable (hk : M.mem k θ) (rk : M.mem r k)
    (lim : ∀ j, M.mem j k → ∃ i, M.mem i k ∧ M.mem j i)
    (seq : M.IsSequenceOfLength pairs s k)
    (hist : RateHistory_d M w E A r u s k)
    (init : LevelRate_d M w E r u)

include hw enum onto chain hk rk seq hist in
theoremₛ rate_at_next (succ : M.SuccessorOf k j) :
    ∃ v, LevelRate_d M w E k v ∧ ExtendsRates_d M E A r s k v := by
  have jk := succ.predecessor_mem
  have rj : Active_d M r j := by
    rcases (succ _).mp rk with lt | eq
    · exact .inr lt
    exact .inl (Z.1.eq_of_same_members _ _ eq)
  obtain_dep ⟨t,jt⟩ := (seq.2.2 _).mp jk
  obtain_dep ⟨nt,all⟩ := (hist _ jk _ jt).2 rj
  obtain_dep ⟨v,nv,pass⟩ := pass_next Z chain hk jk succ nt
  refine ⟨v,nv,?_⟩
  intro i ik ri a ia
  rcases (succ _).mp ik with ij | eq
  · exact pass_chain Z hw enum onto chain hk jk ij ((hist _ ik _ ia).2 ri).1 nt nv
      (all _ ij ri _ ia) pass
  obtain rfl := Z.1.eq_of_same_members _ _ eq
  obtain rfl := seq.2.1.2 _ _ _ ia jt
  exact pass

include hw enum onto chain hk seq hist init in
theoremₛ history_step : ∃ v, RateChoice_d M w E A r u s k v := by
  by_cases eq : r = k
  · subst r
    refine ⟨u,fun _ => rfl,fun _ => ⟨init,?_⟩⟩
    intro j jk kj
    rcases kj with rfl | kj
    · exact (KP.mem_irrefl_d kp _ jk).elim
    exact (KP.mem_irrefl_d kp _ ((chain.1.mem hk).transitive _ jk _ kj)).elim
  by_cases rk : M.mem r k
  · have take (ex : ∃ v, LevelRate_d M w E k v ∧ ExtendsRates_d M E A r s k v) :
        ∃ v, RateChoice_d M w E A r u s k v := by
      obtain_dep ⟨v,h⟩ := ex
      exact ⟨v,fun e => (eq e).elim,fun _ => h⟩
    rcases (chain.1.mem hk).classify Z.1 with empty | ⟨j,_,succ⟩ | lim
    · exact (empty _ rk).elim
    · exact take (rate_at_next Z hw enum onto chain hk rk seq hist succ)
    exact take (rate_at_limit Z hw enum onto chain hk rk lim.2.2 seq hist)
  exact ⟨u,fun _ => rfl,fun a => (a.elim eq rk).elim⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
