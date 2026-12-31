import Formalizations.UniversalNull.KernelDigits
import Formalizations.UniversalNull.MaskDigits
import Formalizations.UniversalNull.SwitchGeneric
import Formalizations.UniversalNull.MarkAgreement

/-! The pricing square transports digits of section probabilities. Intersecting with a base event switches the transported table by that event. -/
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
open RandomInput
variable {Φ Ψ Λ Ξ Δ Θ Φ₁ Ψ₁ Λ₁ Δ₁ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}
open Forest Insertion Samples.Pricing

open Samples Samples.Average Samples.Disintegration Birth BooleanZF
open YesMetaZFC.SetTheory.InnerModel
open Prefix
variable (src : Cba_d pairs Y L o) (pos : PositivePart_d M Y L o B R)
    (cols : PriceColumns_d pairs Y L o B R K H z D V F Φ δ j)

    {χ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (table : ActualTable_d zf w B R b W t A T D F z V K Q X)
    (map : Cbh_d pairs Y L o Y L o χ) (hom : Cbh_d pairs D V z D V z h)
    (comm : ∀ p q a d, ent p q χ → ent p a j → ent q d j → ent a d h)
    (idle : ∀ U a, ent U a Ψ → ent a a h)

variable (action : Cbh_d pairs K H z K H z G)
    (square : ∀ I J, ent I J G → ∃ p q, ent I p δ ∧ ent J q δ ∧ ent p q χ)

include src pos cols stage map in
theoremₛ column_action_map :
    ∃ G, Cbh_d pairs K H z K H z G ∧ ∀ I J, ent I J G → ∃ p q, ent I p δ ∧ ent J q δ ∧ ent p q χ := by
  obtain_dep ⟨_,_,_,reg,ba,_⟩ := stage
  obtain_dep ⟨π,iso,raw,order⟩ := identify_part Z src pos reg
  have first := src.order_iso_l pairs ba.toBoolean_d iso
    (fun _ _ _ _ u v => (order _ _ _ _ u v).symm)
  obtain_dep ⟨L,fl,co⟩ := compose_graph Z cols.1 map
  have low := compose_complete Z cols.1 map co fl
  obtain_dep ⟨G,fg,cg⟩ := compose_graph Z low first
  refine ⟨G,compose_complete Z low first cg fg,?_⟩
  intro I J ij
  obtain_dep ⟨q,iq,qj⟩ := (cg _ _).mp ij
  obtain_dep ⟨p,ip,pq⟩ := (co _ _).mp iq
  obtain_dep ⟨a,_,ja⟩ := cols.1.function.2.2 _ (first.function.output_mem_of_pairMember qj)
  have aj := (raw _ _).mpr ⟨cols.1.function.output_mem_of_pairMember ja,price_principal Z src pos reg cols ja⟩
  exact ⟨p,q,ip,iso.1.2 _ _ _ aj qj ▸ ja,pq⟩

variable (tm : Pricing.Table_d M w D K U)
    (marks : ∀ x, M.mem x D → ∀ n, M.mem n w → ∀ k, M.mem k w → ∀ Y,
      Mark_d M U x n k Y ↔ ∃ X', Mark_d M X x n k X' ∧ ent X' Y G)
    (sw : SwitchedTable_d pairs w D K H z W₁ U T₀)

include hw py src pos cols onto stage table map hom comm idle action square tm marks sw in
theoremₛ kernel_marks (xy : ent x y h) (wb : M.mem W₁ K) (wd : ent W₁ d₀ F)
    (m : Meet_d pairs D V y d₀ d₁) : MarkAgreement_d M w T₀ x X d₁ := by
  have st := stage
  obtain_dep ⟨ord,_,_,reg,ba,_⟩ := st
  have hx := hom.function.input_mem_of_pairMember xy
  have hy := hom.function.output_mem_of_pairMember xy
  intro n hn a ha d hd I J mi mj
  rintro ⟨p,pi,pj⟩
  have pb := (((reg.1 _).mp (mark_mem sw.1 hx hn ha mi)).1 _ pi).1
  obtain_dep ⟨Γ,gs,gp⟩ := internal_generic_l ord enum onto pb (Insertion.proper Z pb)
  obtain_dep ⟨Z₀,hz,mz,_⟩ := tm _ hx _ hn _ ha
  have test := switch_generic Z hw ba wb reg hz gs (sw.2 _ hx _ hn _ ha _ _ mz mi) ⟨p,gp,pi⟩
  have mask := mask_digits Z stage table hy wd m hn hd mj gs ⟨p,gp,pj⟩
  by_cases yes : ∃ p, Γ p ∧ M.mem p W₁
  · obtain_dep ⟨I₀,m₀,iz⟩ := (marks _ hx _ hn _ ha _).mp mz
    obtain_dep ⟨p₀,q₀,i₀p,zq,pq⟩ := square _ _ iz
    obtain_dep ⟨J₀,hj,m₁,hit⟩ := mask.1 yes
    obtain_dep ⟨r,_,jr⟩ := cols.1.function.2.2 _ hj
    exact kernel_digits Z hw py src pos cols enum onto stage table map hom comm idle gs xy hn ha hd m₀ m₁
      i₀p pq jr ((price_trace Z src pos reg cols gs zq).mp (test.1 yes))
      ((price_trace Z src pos reg cols gs jr).mp hit)
  exact ⟨fun i hi => (test.2 yes i hi).elim,fun i hi => (mask.2 yes i hi).elim⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
