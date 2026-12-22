import Formalizations.UniversalNull.HistoryStep

/-! Internal transfinite dependent choice builds the entire tail of state names even when the ordinal is externally ill-founded. -/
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

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate GenerateRates_d / generateRates_m (v s u r A E w) bound in M using I₀ :=
  ⟪∀ k, Formula.satisfies_isSequenceOfLength_iff(s,k) → rateChoice_sat_l(w,E,A,r,u,s,k,v)⟫

include hw enum onto chain init in
theoremₛ run_rates : ∃ s, M.IsSequenceOfLength pairs s θ ∧ RateHistory_d M w E A r u s θ := by
  let ρ := (((((Definable.nilEnv w).push w).push E).push A).push r).push u
  let φ : BinarySchema 5 := {code := closedₛ[generateRates_m_freeClosed] generateRates_m}
  have read s v : φ.denote ρ s v ↔ GenerateRates_d pairs v s u r A E w :=
    readₛ generateRates_sat_l pairs Z.1 ((ρ.push s).push v)
  have valid {k s} (run : M.IsRecursiveSequence pairs (φ.denote ρ) s k) :
      RateHistory_d M w E A r u s k := by
    intro i ik t it
    obtain_dep ⟨a,res,go⟩ := run.2 _ ik _ it
    have ord := run.1.1
    have len : M.IsSequenceOfLength pairs a i := by
      refine ⟨ord.mem ik,⟨res.1,fun j b c jb jc =>
        run.1.2.1.2 j b c ((res.2 j b).mp jb).2 ((res.2 j c).mp jc).2⟩,?_⟩
      intro j
      exact ⟨fun ji => ((run.1.2.2 j).mp (ord.transitive _ ik _ ji)).imp
        fun v jv => (res.2 j v).mpr ⟨ji,jv⟩,fun ⟨v,jv⟩ => ((res.2 j v).mp jv).1⟩
    obtain_dep ⟨first,more⟩ := (read _ _).mp go i len
    exact ⟨first,fun ri => ⟨(more ri).1,fun j ji rj v jv =>
      (more ri).2 _ ji rj _ ((res.2 _ _).mpr ⟨ji,jv⟩)⟩⟩
  have step k s (hk : M.mem k θ) (run : M.IsRecursiveSequence pairs (φ.denote ρ) s k) :
      ∃ v, φ.denote ρ s v := by
    obtain_dep ⟨v,pick⟩ := history_step Z hw enum onto chain hk run.1 (valid run) init
    refine ⟨v,(read _ _).mpr ?_⟩
    intro i len
    have eq := Z.1.eq_of_same_members i k fun j => (len.2.2 j).trans (run.1.2.2 j).symm
    exact eq.symm ▸ pick
  obtain_dep ⟨s,run⟩ := ZFC.transfinite_dependent_choice_l pairs Z hw chain.1 φ ρ step
  exact ⟨s,run.1,valid run⟩

include hw enum onto chain hk rk in
theoremₛ chain_square
    (first : PriceLevel_d M E r D V b C S f)
    (last : PriceLevel_d M E k U T c X R h)
    (map : PriceLink_d M A r k L I) :
    StateSquare_d M w D V b C S f U T c X R h L I := by
  intro t nt
  have ini : LevelRate_d M w E r t := ⟨D,V,b,C,S,f,first,nt⟩
  obtain_dep ⟨s,len,hist⟩ := run_rates Z hw enum onto chain ini
  have hr := chain.1.transitive _ hk _ rk
  obtain_dep ⟨a,ra⟩ := (len.2.2 _).mp hr
  obtain rfl := (hist _ hr _ ra).1 rfl
  obtain_dep ⟨v,kv⟩ := (len.2.2 _).mp hk
  obtain_dep ⟨rt,all⟩ := (hist _ hk _ kv).2 (.inr rk)
  obtain_dep ⟨l,tl,ok⟩ := read_pass Z rows edges last map (all _ rk (.inl rfl) _ ra)
  exact ⟨l,v,tl,read_level rows last rt,ok⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
