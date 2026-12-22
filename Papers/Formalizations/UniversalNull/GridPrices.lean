import Formalizations.UniversalNull.GridFamily
import Formalizations.UniversalNull.PricedColumn
import Formalizations.UniversalNull.FaFirst
import Formalizations.UniversalNull.FaGrid

/-! The two columns have separate hypotheses for their relative and absolute state extension properties. -/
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
open Forest Insertion Samples BooleanZF Compression Support
variable {D' V' b' U' T' c' C' S' R' A' z' H' Q' g' f' : M.Domain}
variable {B₀ R₀ A₀ T₀ Φ Ψ B₁ B₂ : M.Domain}
variable (base : Cba_d pairs K R₀ o) (left : Old_d pairs K R₀ o B₀)
    (mid : Old_d pairs K R₀ o B₁) (sub : M.MemberSubset B₀ B₁)
variable (src : OrderPair_d pairs R₀ o B₀ K U T c H R u r)
    (oa : Cond_order_d M A S A)
    (other : Projection_d pairs A S U T q) (offer : Section_d pairs A S U T q m)
    (grid : Grid_d M H R A S r q D V)
    (pr : Projection_d pairs D V H R j)
    (fst : ∀ x h, ent x h j ↔ M.mem x D ∧ ∃ a, KPair_d M x h a)
    (snd : ∀ x a, ent x a l ↔ M.mem x D ∧ ∃ h, KPair_d M x h a)
    (alg : Cba_d pairs A₀ T₀ z) (ro : Regular_d M D V A₀ T₀ z)
    (col : ColumnMap_d pairs K R₀ o A₀ T₀ z j Φ)
    (hom : Cbh_d pairs K R₀ o A₀ T₀ z Φ)
variable {Y₀ L₀ z₀ : M.Domain}
    (factor : Cba_d pairs Y₀ L₀ z₀)
    (pos : PositiveCarrier_d pairs Y₀ L₀ z₀ A S d)
    (ps : Projection_d pairs D V A S l)
    (col' : ColumnMap_d pairs Y₀ L₀ z₀ A₀ T₀ z l Ψ)
    (hom' : Cbh_d pairs Y₀ L₀ z₀ A₀ T₀ z Ψ)

include base left src other grid snd alg ro factor pos ps col' in
theoremₛ grid_factor (copy : Multiplied_d pairs K R₀ o D A₀ B₀ Q) :
    ExactImage_d M Y₀ Ψ Q := by
  obtain_dep ⟨H',R',u',U',T',c',r',one,img⟩ := copy
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ :=
    order_pair_unique Z base left (whole_old Z K R₀ o) src one
  have od := Insertion.order Z grid (part_order Z base (fun _ h => h) src.2.1.1)
    (part_order Z factor (fun _ h => h) pos.1)
  obtain_dep ⟨X,_,a,_,eq⟩ := actual_column Z factor od ps ro alg col' pos
  have b := grid_base Z other grid snd img
  have qx := Z.1.eq_of_same_members Q X fun y => (b _).trans (a _).symm
  exact qx.symm ▸ eq

include hw base left src other grid pr fst alg ro col hom factor pos in
theoremₛ add_grid_factor (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (fa : Fa_d pairs w U T c A S q) :
    PaidLeg_d pairs w K R₀ o A₀ T₀ z Φ ∧ ExtendsPrices_d pairs w K R₀ o A₀ T₀ z Φ := by
  have oh := part_order Z base (fun _ h => h) src.2.1.1
  have oa := part_order Z factor (fun _ h => h) pos.1
  have ou := part_order Z base left.1 src.1.1
  apply priced_column Z hw base (Insertion.order Z grid oh oa) pr ro alg col src.2.1 hom enum onto
  apply fa_first Z grid enum onto oh oa src.2.2.1 other src.2.1.2.2.1 src.2.1.2.2.2 pr fst
  intro X W f rev pf read
  exact fa_grid Z hw ou oa other src.1.2.2.1 src.1.2.2.2 enum onto fa oh src.2.2.1
    src.2.1.2.2.1 src.2.1.2.2.2 rev pf read

include hw base left src other grid snd alg ro factor pos ps col' hom' in
theoremₛ add_grid_column (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (fa : PricesOver_d pairs w R₀ o B₀ K) :
    PaidLeg_d pairs w Y₀ L₀ z₀ A₀ T₀ z Ψ ∧ ExtendsPrices_d pairs w Y₀ L₀ z₀ A₀ T₀ z Ψ := by
  have oh := part_order Z base (fun _ h => h) src.2.1.1
  have oa := part_order Z factor (fun _ h => h) pos.1
  have ou := part_order Z base left.1 src.1.1
  apply priced_column Z hw factor (Insertion.order Z grid oh oa) ps ro alg col' pos hom' enum onto
  exact fa_grid Z hw ou oh src.2.2.1 src.1.2.2.1 src.1.2.2.2 enum onto (fa _ _ _ _ _ _ _ src)
    oa other pos.2.2.1 pos.2.2.2 grid ps snd

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
