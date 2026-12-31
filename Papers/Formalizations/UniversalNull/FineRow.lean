import Formalizations.UniversalNull.CubeKey
import Formalizations.UniversalNull.CompressionLoss
import Formalizations.UniversalNull.FineTube

/-! A row on an internal finite ordinal. The only discarded cylinder contains the all-ones path. -/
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
variable {B₀ R₀ K₃ H₀ C₀ S₀ f₀ F₀ G₀ k₀ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (adm : Admissible_d pairs w P h l)
    (table : ActualTable_d zf w B R b W t A T D F z V K Q X₁)
open BooleanZF Samples Samples.Mesh Birth
variable {χ π Γ χ₀ : M.Domain}
open Prefix Support

variable (Λ₀ : kpair_convention_l.Interpretation M) in
set_predicate FineRow_d / fineRow_m (w P L d E O) in M using Λ₀ :=
  ⟪E ∈ w ∧ (∃ e, e ∈ E) ∧ Prefix.cellRow_sat_l(w,P,E,O) ∧
    (∀ c A, entry_sat_l(c,A,O) → A ⊆ L ∧ CantorMass.tiny_sat_l(w,d,A)) ∧
    ∃ T, CantorMass.tiny_sat_l(w,d,T) ∧ ∀ x ∈ L, x ∉ T →
        ∃ c A, entry_sat_l(c,A,O) ∧ x ∈ A⟫

include hw py in
theoremₛ fine_row (cl : Clopen_d M w P L) (ne : ∃ x, M.mem x L) (hd : M.mem d w) :
    ∃ E O, FineRow_d pairs w P L d E O := by
  obtain_dep ⟨n,hn,dn,big⟩ := room_to_shrink Z hw py cl ne hd
  obtain_dep ⟨l,hl,dec⟩ := cl.2
  obtain_dep ⟨m,hm,nm,lm⟩ := join_nat Z hw hn hl
  obtain_dep ⟨G,fg,cls,cov⟩ := finite_tubes Z hw P hm
  obtainₛ S,cut := ⟪A ∈ G | A ⊆ L ∧ w ∉ A⟫
  have fs := ZF.finite_subset_l pairs zf fg (Y := S) (fun _ h => ((cut _).mp h).1)
  obtain_dep ⟨E,he,O,bij⟩ := finite_size Z hw fs
  have fO := bij.1.1
  obtain_dep ⟨T,cap⟩ := tube Z P m w
  have small := tube_bits Z hw py hm (fun _ h => h) (CantorMass.refl Z m) cap
  have cover : ∀ x, M.mem x L → ¬ M.mem x T → ∃ A, M.mem A S ∧ M.mem x A := by
    intro x hx xt
    obtain_dep ⟨A,ha,xa⟩ := cov x (cl.1 _ hx)
    obtain_dep ⟨a,cyl⟩ := cls _ ha
    have ax := ((cyl x).mp xa).2
    refine ⟨A,(cut _).mpr ⟨ha,?_,?_⟩,xa⟩
    · intro y ya
      obtain ⟨hy,ay⟩ := (cyl _).mp ya
      exact dec x hx y hy (trim lm (link (CantorMass.flip ax) ay))
    intro wa
    exact xt ((cap x).mpr ⟨cl.1 _ hx,link (CantorMass.flip ((cyl w).mp wa).2) ax⟩)
  have dm : M.MemberSubset d m :=
    fun i hi => nm i ((hw.isOrdinal kp).mem hn |>.transitive d dn i hi)
  refine ⟨E,O,he,?_,⟨?_,?_,?_⟩,?_,T,soften Z small dm (fun _ h => h),?_⟩
  · by_contra empty
    apply big
    apply soften Z small nm
    intro x hx
    by_contra xt
    obtain_dep ⟨A,ha,_⟩ := cover x hx xt
    obtain_dep ⟨e,ee,_⟩ := bij.2 A ha
    exact empty ⟨e,ee⟩
  · obtainₛ Q,pq := ⟪𝒫(P)⟫
    refine ⟨Q,pq,fO.1,fO.2.1,?_⟩
    intro e ee
    obtain_dep ⟨A,ha,ea⟩ := fO.2.2 _ ee
    exact ⟨A,(pq _).mpr (fun x h => cl.1 _ (((cut _).mp ha).2.1 x h)),ea⟩
  · intro c A ca
    obtain ⟨ha,_,off⟩ := (cut _).mp (fO.output_mem_of_pairMember ca)
    obtain_dep ⟨a,cyl⟩ := cls _ ha
    exact tube_as_cell Z hw py hm cyl off
  · intro c e A B x ca eb xa xb
    obtain_dep ⟨_,ta⟩ := cls _ ((cut _).mp (fO.output_mem_of_pairMember ca)).1
    obtain_dep ⟨_,tb⟩ := cls _ ((cut _).mp (fO.output_mem_of_pairMember eb)).1
    have eq := same_tubes Z ta tb xa xb
    have ce := bij.1.2 _ _ _ ca (eq.symm ▸ eb)
    rw [ce]
    exact fun _ => Iff.rfl
  · intro c A ca
    obtain ⟨ha,al,_⟩ := (cut _).mp (fO.output_mem_of_pairMember ca)
    obtain_dep ⟨_,cyl⟩ := cls _ ha
    exact ⟨al,soften Z (tube_bits Z hw py hm (fun _ h => h) (CantorMass.refl Z m) cyl)
      dm (fun _ h => h)⟩
  intro x hx xt
  obtain_dep ⟨A,ha,xa⟩ := cover x hx xt
  obtain_dep ⟨e,_,ea⟩ := bij.2 A ha
  exact ⟨e,A,ea,xa⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
