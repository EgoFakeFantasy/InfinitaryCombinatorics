import Formalizations.UniversalNull.SelectSlot
import Formalizations.UniversalNull.SlotFloor
import Formalizations.UniversalNull.ForwardAverage
import Formalizations.UniversalNull.TablePieces
import Formalizations.UniversalNull.PriceColumns

/-! Each table lives over one extension. Every nonempty cell is live there, and one paid event in the union selects an actual cell in that same extension. -/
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
open Forest Insertion Samples Samples.Pricing Samples.Disintegration Birth BooleanZF
variable {Γ Ψ Φ : M.Domain}
open RandomInput Prefix Support Compression
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
variable (od : Cond_order_d M E₀ T₀ E₀) (hc : M.mem c₀ E₀)
    (top : ∀ p, M.mem p E₀ → ent p c₀ T₀)
    (nt : NamedCharge_d M w E₀ T₀ c₀ D V z t₀)
variable (table : ActualTable_d zf w B R b W t A T D F z V K Q X₁)
    (base : Cba_d pairs Y L o) (pos : PositivePart_d M Y L o B R)
    (cols : PriceColumns_d pairs Y L o B R K H z D V F Φ δ j)
    (ns : NamedCharge_d M w E₀ T₀ c₀ Y L o σ)
    (avg : ForwardAverage_d M w E₀ T₀ c₀ Y L o K H z D V z δ X₁ σ t₀)
variable {S' : M.Domain}

section
variable (I₀ : kpair_convention_l.Interpretation M)

set_predicate ForwardSlot_d / forwardSlot_m (w N O l D V μ ν E T c t a) in M using I₀ :=
  ⟪∃ h F Q, Insertion.projection_sat_l(E,T,N,O,h) ∧ section_sat_l(E,T,N,O,h,F) ∧
    composite_sat_l(ν,F,Q) ∧ fa_sat_l(w,N,O,l,E,T,h) ∧ cellTruth_sat_l(E,T,c,D,V,t,a,μ,Q)⟫

set_predicate ForwardRow_d / forwardRow_m (w Y L o K H D V z δ X Ψ N O l μ ν S G) in M using I₀ :=
  ⟪∃ E T c σ t, cond_order_sat_l(E,T,E) ∧ c ∈ E ∧ (∀ p ∈ E, entry_sat_l(p,c,T)) ∧
    namedCharge_sat_l(w,E,T,c,Y,L,o,σ) ∧
    forwardAverage_sat_l(w,E,T,c,Y,L,o,K,H,z,D,V,z,δ,X,σ,t) ∧
    (∀ q ∈ S, ∃ p ∈ E, chargeAt_sat_l(E,T,c,σ,q,p)) ∧
    ∀ U ∈ G, ∀ a, entry_sat_l(U,a,Ψ) → forwardSlot_sat_l(w,N,O,l,D,V,μ,ν,E,T,c,t,a)⟫

set_predicate WindowCells_d / windowCells_m (w P G) in M using I₀ :=
  ⟪finite_sat_l(w,G) ∧ (∃ U, U ∈ G) ∧ ∀ U ∈ G, CantorMass.clopen_sat_l(w,P,U) ∧ ∃ x, x ∈ U⟫

set_predicate RowPays_d / rowPays_m (w B R D V Ψ X S G x) in M using I₀ :=
  ⟪∃ p ∈ S, ∃ U i d W, Formula.satisfies_isUnion_iff(U,G) ∧ entry_sat_l(U,i,Ψ) ∧
    BooleanZF.meet_sat_d(D,V,x,i,d) ∧ rpr_sat_l(B,R,B,p,W) ∧ markFloor_sat_l(w,X,d,W)⟫
end

include hw py onto stage od hc top table base pos cols ns avg in
theoremₛ pay_slot (ua : ent U a Ψ) (ne : ∃ x, M.mem x U) : ChargeAt_d M E₀ T₀ c₀ t₀ a c₀ := by
  have st := stage
  obtain_dep ⟨_,hb,great,reg,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cm,_⟩ := st
  obtain_dep ⟨W',_,wb⟩ := cols.2.2.2.2.1 _ hb
  have high x (hx : M.mem x Y) : ent x b L := by
    by_cases e : x = o
    · exact e.symm ▸ base.bot_le _ ((pos.1 _).mp hb).1
    exact ((pos.2 _ _).mp (great _ ((pos.1 _).mpr ⟨hx,e⟩))).2.2
  have carry : CarriesAt_d M E₀ T₀ c₀ Y L σ b c₀ :=
    fun _ _ _ x hx hit => ⟨x,hx,base.order.refl _ hx,high _ hx,hit⟩
  exact average_floor Z hw od hc top enum onto reg avg (cm.2 _ _ ua).2.1
    (cols.1.function.input_mem_of_pairMember wb) wb (slot_floor Z hw py stage enum onto table ua ne _)
    hc (carries_positive Z hw od base hc top enum onto ns carry hc ((pos.1 _).mp hb).1) ns

include hw py onto stage part od hc top cols ns avg in
theoremₛ pay_row (cells : WindowCells_d pairs w P G)
    (support : ∀ q, M.mem q S' → ∃ p, M.mem p E₀ ∧ ChargeAt_d M E₀ T₀ c₀ σ q p)
    (hx : M.mem x D) (pay : RowPays_d pairs w B R D V Ψ X₁ S' G x) :
    ∃ U, M.mem U G ∧ ∃ a, ent U a Ψ ∧ CanMeet_d pairs E₀ T₀ c₀ t₀ D V x a := by
  have st := stage
  obtain_dep ⟨_,_,_,reg,_⟩ := st
  obtain_dep ⟨q,hq,U,i,d,W',un,ui,m,pr,low⟩ := pay
  obtain_dep ⟨W'',other,wq⟩ := cols.2.2.2.2.1 _ (pr.1.1 _ pr.2.1).1
  obtain rfl := pr.unique_l zf other
  obtain_dep ⟨p,hp,hit⟩ := support _ hq
  have positive := average_floor Z hw od hc top enum onto reg avg m.1
    (cols.1.function.input_mem_of_pairMember wq) wq low hp hit ns
  exact select_slot Z hw py enum onto stage part od hc top avg.1 hx cells.1
    (fun _ h => (cells.2.2 _ h).1) _ _ un cells.2.1 ui ⟨d,m,p,hp,positive⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
