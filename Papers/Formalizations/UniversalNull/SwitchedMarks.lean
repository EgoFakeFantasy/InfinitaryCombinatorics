import Formalizations.UniversalNull.MappedMarks
import Formalizations.UniversalNull.MaskedMoment
import Formalizations.UniversalNull.BooleanSplit

/-! Multiplying a Boolean-valued real by the indicator of an event. Digit zero receives the entire complement of the event. -/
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
open Forest Insertion Samples.Disintegration RandomInput
variable (alg : Cba_d pairs B S z) (tab : Pricing.Table_d M w A B T) (wb : M.mem W B)
    (hx : M.mem x A) (st : State_d pairs B S z U)

section
variable (Λ : kpair_convention_l.Interpretation M)
set_predicate SwitchedMark_d / switchedMark_m (B S z W k X Y) in M using Λ :=
  ⟪Y ∈ B ∧ ∀ U, Birth.state_sat_l(B,S,z,U) →
    (W ∈ U → (Y ∈ U ↔ X ∈ U)) ∧ (¬ W ∈ U → (Y ∈ U ↔ Formula.satisfies_isEmpty_iff(k)))⟫

set_predicate SwitchedTable_d / switchedTable_m (w A B S z W T Q) in M using Λ :=
  ⟪Pricing.table_sat_l(w,A,B,Q) ∧ ∀ x ∈ A, ∀ n ∈ w, ∀ k ∈ w, ∀ X Y,
    mark_sat_l(T,x,n,k,X) → mark_sat_l(Q,x,n,k,Y) → SwitchedMark_d(B,S,z,W,k,X,Y)⟫
end

include alg wb in
theoremₛ switch_mark (hb : M.mem X B) (k : M.Domain) :
    ∃ Y, SwitchedMark_d pairs B S z W k X Y := by
  by_cases empty : ∀ i, ¬ M.mem i k
  · obtain_dep ⟨N,nx⟩ := alg.imp X z hb alg.bot_mem
    obtain_dep ⟨D,m⟩ := alg.meet W N wb nx.1
    obtain_dep ⟨Y,ny⟩ := alg.imp D z m.1 alg.bot_mem
    refine ⟨Y,ny.1,?_⟩
    intro U st
    rw [st.2.2.2 _ m.1 _ ny,st.2.2.1 _ wb _ nx.1 _ m,st.2.2.2 _ hb _ nx]
    exact ⟨fun h => by simp [h],fun h => by simp [h,empty]⟩
  obtain_dep ⟨Y,m⟩ := alg.meet W X wb hb
  refine ⟨Y,m.1,?_⟩
  intro U st
  rw [st.2.2.1 _ wb _ hb _ m]
  exact ⟨fun h => by simp [h],fun h => by simp [h,empty]⟩

include alg hw in
theoremₛ switch_unique (a : SwitchedMark_d pairs B S z W k X Y)
    (b : SwitchedMark_d pairs B S z W k X V) : Y = V := by
  have test U (st : State_d pairs B S z U) : M.mem Y U ↔ M.mem V U := by
    by_cases w : M.mem W U
    · exact ((a.2 _ st).1 w).trans ((b.2 _ st).1 w).symm
    exact ((a.2 _ st).2 w).trans ((b.2 _ st).2 w).symm
  exact alg.order.antisymm _ _ a.1 b.1
    (states_test Z hw alg.toBoolean_d a.1 b.1 (fun _ st => (test _ st).mp))
    (states_test Z hw alg.toBoolean_d b.1 a.1 (fun _ st => (test _ st).mpr))

include hw alg tab wb in
theoremₛ switched_marks : ∃ Q, SwitchedTable_d pairs w A B S z W T Q := by
  obtainₛ D,dd := ⟪w × w⟫ using pairs
  obtainₛ E,ee := ⟪A × D⟫ using pairs
  obtainₛ L,un := ⟪E ∪ B⟫
  obtainₛ Q,_gr,rule := ⟪a,Y ∈ L | ∃ x n k X,
    Pricing.label_sat_l(a,x,n,k) ∧ entry_sat_l(a,X,T) ∧ switchedMark_sat_l(B,S,z,W,k,X,Y)⟫ using pairs
  have spec x (hx : M.mem x A) n (hn : M.mem n w) k (hk : M.mem k w) X Y
      (mx : Mark_d M T x n k X) (my : Mark_d M Q x n k Y) :
      SwitchedMark_d pairs B S z W k X Y := by
    obtain ⟨a,⟨c,nc,ac⟩,ay⟩ := my
    obtain_dep ⟨_,_,x',n',k',X',⟨d,nd,ad⟩,ax,s⟩ := (rule _ _).mp ay
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ac ad
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M nc nd
    obtain_dep ⟨Z',_,_,uniq⟩ := tab _ hx _ hn _ hk
    have eq := (uniq _ ⟨a,⟨c,nc,ac⟩,ax⟩).symm.trans (uniq _ mx)
    exact eq ▸ s
  refine ⟨Q,?_,spec⟩
  intro x hx n hn k hk
  obtain_dep ⟨X,hX,mx,_⟩ := tab _ hx _ hn _ hk
  obtain_dep ⟨Y,sw⟩ := switch_mark Z alg wb hX k
  refine ⟨Y,sw.1,?_,fun V mv => switch_unique Z hw alg sw (spec _ hx _ hn _ hk _ _ mx mv)⟩
  obtain ⟨a,⟨c,nc,ac⟩,ax⟩ := mx
  exact ⟨a,⟨c,nc,ac⟩,(rule _ _).mpr ⟨(un _).mpr (.inl ((ee _).mpr
    ⟨x,hx,c,(dd _).mpr ⟨n,hn,k,hk,nc⟩,ac⟩)),(un _).mpr (.inr sw.1),
    x,n,k,X,⟨c,nc,ac⟩,ax,sw⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
