import Formalizations.UniversalNull.ColumnPrices
import Formalizations.UniversalNull.CohenVertex
import Formalizations.UniversalNull.ThreadSize

/-! A Cohen cut under CH, with countable action and a small top extending every prescribed strictly positive probability. -/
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
open Forest RandomInput Insertion Samples
open Samples.Pricing

include hw in
theoremₛ small_regular (sa : Ground.Level_d pairs w a) (oc : Cond_order_d M C S C)
    (small : card C a) (reg : Regular_d M C S A R z) (alg : BooleanZF.Cba_d pairs A R z)
    (prob : Probability_d pairs w A R z σ) : card A a := by
  obtain_dep ⟨U,_,_,_,_,_,stage⟩ := open_part Z oc
  obtain rfl := Z.1.eq_of_same_members U A fun x => (stage.1.1 x).trans (reg.1 x).symm
  exact small_open_part Z hw sa small stage ⟨_,R,z,σ,reg,alg,prob⟩

variable (base : BooleanZF.Cba_d pairs K L o) (part : PositivePart_d M K L o D V)

include base part in
theoremₛ part_unit (hp : M.mem p D) : ∃ b, M.mem b D ∧ ∀ x, M.mem x D → ent x b V := by
  obtain_dep ⟨b,ub⟩ := base.sup K (fun _ h => h)
  obtain ⟨pk,np⟩ := (part.1 _).mp hp
  have hb := (part.1 _).mpr ⟨ub.1,fun eq => np
    (base.order.antisymm _ _ pk base.bot_mem (eq ▸ ub.2.1 p pk) (base.bot_le p pk))⟩
  exact ⟨b,hb,fun x hx => (part.2 _ _).mpr ⟨hx,hb,ub.2.1 _ ((part.1 _).mp hx).1⟩⟩

include hw base part in
theoremₛ small_cohen (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (sa : Ground.Level_d pairs w a) (hp : M.mem p D) (small : card D a)
    (st : card T w) (ne : ∃ c, M.mem c T) (prob : Probability_d pairs w K L o σ) :
    ∃ A R z X G F E W τ, CohenVertex_d pairs w T K L o A R z X G F E W ∧
      card A a ∧ (∃ y, M.mem y A ∧ y ≠ z) ∧ ExtendsPrices_d pairs w K L o A R z F ∧
      Probability_d pairs w A R z τ ∧ Marginal_d M F σ τ := by
  obtain_dep ⟨A,R,z,X,G,F,E,W,Y,J,C,S,f,g,U,vertex,count,grid⟩ :=
    cohen_vertex Z hw base part hp st ne
  obtain ⟨ordinary,oc,pr,pg,co,reg,alg,col,_⟩ := grid
  obtain_dep ⟨b,hb,top⟩ := part_unit Z base part hp
  have od := part_order Z base (fun _ h => h) part
  have paid := fa_countable_factor Z hw od oc pr hb top enum onto ordinary pg co count
  have all := column_prices Z hw enum onto od hb top base alg reg vertex.2.1
    vertex.2.2.1 vertex.2.2.2.1 col paid
  obtain_dep ⟨τ,pt,agree⟩ := all σ prob
  have ia : M.IsInfiniteCardinal pairs w a :=
    ⟨sa.1.1,inc Z (sa.1.1.1.transitive.memberSubset sa.1.2.1)⟩
  have size := ZF.infinite_product_l pairs zf hw ia small (CantorMass.trans Z count ia.2) ordinary.1
  obtain_dep ⟨y,hy,py⟩ := vertex.2.1.function.2.2 _ ((part.1 _).mp hp).1
  have live : y ≠ z := fun eq => ((part.1 _).mp hp).2
    (vertex.2.2.1 _ _ _ (eq ▸ py) vertex.2.1.zero)
  exact ⟨A,R,z,X,G,F,E,W,τ,vertex,small_regular Z hw sa oc size reg alg pt,⟨y,hy,live⟩,all,pt,agree⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
