import Formalizations.UniversalNull.OneTop
import Formalizations.UniversalNull.DiagramMarks
import Formalizations.UniversalNull.FaUnit

/-! A single ordinal carries the support, the only active serial and its name at the initial condition. -/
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
variable {θ θ₀ θ₁ Δ Λ Γ Ψ Φ Ω Θ : M.Domain}
variable (oc : M.IsOrdinal c) (sk : M.IsCardinalSuccessor pairs k a)
variable {F₀ F₁ N₀ N₁ R₀ R₁ D₀ D₁ H₀ H₁ h₀ h₁ v₀ v₁ : M.Domain}
variable (col : M.IsSetInjectionFromTo pairs Λ D k)
variable (idx : ∀ i, M.mem i I ↔ Layout_d pairs c u Λ i)
open Forest RandomInput Insertion Samples
variable (single : ∀ x, M.mem x E ↔ x = u)
    (diag : ∀ x y, ent x y v ↔ M.mem x E ∧ y = x)
    (empty : ∀ x, ¬ M.mem x u)

include single diag in
theoremₛ symbol_order : Cond_order_d M E v E := by
  refine ⟨fun x hx => (diag _ _).mpr ⟨hx,rfl⟩,?_,?_⟩
  · intro x y z hx _ hz _ _
    exact (diag _ _).mpr ⟨hx,((single _).mp hz).trans ((single _).mp hx).symm⟩
  intro x _ bad
  exact ((diag _ _).mp bad).2.symm

include single diag empty in
theoremₛ symbol_rank (ord : M.IsOrdinal E) (ff : fn v E E) : Or_subset_rank_d pairs E E v := by
  refine ⟨ord,⟨⟨ff,fun _ _ _ ax bx => ((diag _ _).mp ax).2.symm.trans ((diag _ _).mp bx).2⟩,
    fun x hx => ⟨x,hx,(diag _ _).mpr ⟨hx,rfl⟩⟩⟩,?_⟩
  intro a i ai j
  obtain ⟨ha,rfl⟩ := (diag _ _).mp ai
  obtain rfl := (single _).mp ha
  exact ⟨fun x => (empty _ x).elim,fun ⟨_,_,x,_⟩ => (empty _ x).elim⟩

include hw single diag empty in
theoremₛ origin_serial (ek : M.mem E k) (ea : M.MemberSubset E a) :
    Printable_d pairs w a k E E v v ∧ FitsMarks_d M u E E v v u u ∧
    ∃ A T z f, Regular_d M E v A T z ∧ BooleanZF.Cba_d pairs A T z ∧
      TaggedTop_d pairs E v A T z f ∧ ent u E f := by
  have du := (single u).mpr rfl
  have ord := symbol_order single diag
  have res : Restricted_d M E v v := fun x y => ⟨fun h => by
    obtain ⟨hx,rfl⟩ := (diag _ _).mp h
    exact ⟨hx,hx,h⟩,fun h => h.2.2⟩
  have edge {x y} (hx : M.mem x E) (hy : M.mem y E) :=
    (diag x y).mpr ⟨hx,((single _).mp hy).trans ((single _).mp hx).symm⟩
  obtain_dep ⟨A,T,z,σ,reg,alg,pf⟩ := directed_order_price Z hw ord du res
    (fun _ hx _ hy => ⟨u,du,edge du hx,edge du hy⟩)
  obtain_dep ⟨f,num,uf⟩ := one_top_serial Z single diag reg alg
  exact ⟨⟨ek,ea,⟨u,du,ea _ du⟩,fun x hx => ⟨x,hx,edge hx hx⟩,
    fun _ hp _ hq _ _ _ _ => ((single _).mp hp).trans ((single _).mp hq).symm,A,T,z,f,σ,alg,num,pf⟩,
    ⟨fun _ h => (empty _ h).elim,⟨u,du,edge du du,fun _ h => edge h du⟩,
      fun _ h => (empty _ h).elim⟩,A,T,z,f,reg,alg,num,uf⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
