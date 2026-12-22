import Formalizations.UniversalNull.LiftedDigits
import Formalizations.UniversalNull.InputPath
import Formalizations.UniversalNull.SectionExtension

/-! Comparison of the two ground price tables along a projection, without choosing compatible representatives. -/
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
    (old : RandomStage_d pairs w P B₀ R₀ b₀ K₃ H₀ o A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ K₀ E₀ F₀ G₀ k₀ Ψ₁ Φ₁)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (pq : Projection_d pairs B R B₀ R₀ q)
    (sec : Section_d pairs B R B₀ R₀ q Δ)
    (path : InputPath_d pairs K₀ E₀ o Φ₁ Ψ₁ D V z Φ Ψ Δ h)
open Samples Samples.Mesh Samples.Pricing Samples.Average Birth
variable {Q₀ : M.Domain}
    (table₀ : ActualTable_d zf w B₀ R₀ b₀ W₀ t₀ A₀ T₀ K₀ F₀ o E₀ K₃ Q₀ X₀)
    (table : ActualTable_d zf w B R b W t A T D F z V K Q X₁)

variable (M : Structure.{u}) in
set_predicate ProjectedDigits_d / projectedDigits_m (w X₀ X₁ h q) in M :=
  ⟪∀ X x, entry_sat_l(X,x,h) → ∀ n ∈ w, ∀ a ∈ w, ∀ d ∈ w, ∀ I J,
    Pricing.mark_sat_l(X₀,X,n,a,I) → Pricing.mark_sat_l(X₁,x,n,d,J) →
    (∃ p ∈ J, ∃ r ∈ I, entry_sat_l(p,r,q)) →
    (∀ i ∈ a, i ∈ d ∨ Formula.satisfies_extensionalEq_iff_eq(i,d)) ∧
    (∀ i ∈ d, i ∈ a ∨ Formula.satisfies_extensionalEq_iff_eq(i,a))⟫

include hw py onto old stage pq sec path table₀ table in
theoremₛ projected_digits : ProjectedDigits_d M w X₀ X₁ h q := by
  rintro X x xx n hn a ha d hd I J m₀ m ⟨p,pj,r,ri,pr⟩
  have st := old
  obtain_dep ⟨ord₀,hb₀,top₀,base₀,_,names₀,_⟩ := st
  have st := stage
  obtain_dep ⟨ord,hb,top,base,_,names,_⟩ := st
  have tab₀ : Pricing.Table_d M w K₀ K₃ X₀ := by
    obtain_dep ⟨_,_,_,_,_,_,_,tab⟩ := table₀
    exact tab
  have tab : Pricing.Table_d M w D K X₁ := by
    obtain_dep ⟨_,_,_,_,_,_,_,tab⟩ := table
    exact tab
  have hom := path.1
  have hp := (((base.1 _).mp (mark_mem tab (hom.function.output_mem_of_pairMember xx)
    hn hd m)).1 _ pj).1
  have hr := (((base₀.1 _).mp (mark_mem tab₀ (hom.function.input_mem_of_pairMember xx)
    hn ha m₀)).1 _ ri).1
  obtain_dep ⟨Ω,gen,gp⟩ := internal_generic_l ord enum onto hp (proper Z hp)
  have gb := gen.upward _ _ gp hb (top _ hp)
  obtain_dep ⟨ι,chk,all,inj⟩ := check_map_l ord zf gen gb
  obtain_dep ⟨A',va⟩ := name_value_l (R := R) (z := B) (U := Ω) names.1
  obtain_dep ⟨T',vt⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.1
  obtain_dep ⟨P',vp⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.2.1
  have nat := (checked_law Z (preserves_zfc_l ord Z gen) ι inj all hw py).1
  have random := Prefix.read_full_random Z ord gen ι hw py names inj all hb gb va vt vp
  let Ω₀ := projected M B₀ R₀ q Ω
  have gs : Generic_d M B₀ R₀ B₀ Ω₀ := project_generic Z ord₀ pq gen
  have gr : Ω₀ r := ⟨hr,p,r,gp,pr,ord₀.refl r hr⟩
  have gb₀ := gs.upward _ _ gr hb₀ (top₀ _ hr)
  obtain_dep ⟨e,ce,ei,ef,j,ji,jf,comm,_⟩ := section_extension Z ord₀ ord pq hb₀ top₀ gen sec gb ι chk
  obtain_dep ⟨A₀',va₀⟩ := name_value_l (R := R₀) (z := B₀) (U := Ω₀) names₀.1
  obtain_dep ⟨T₀',vt₀⟩ := name_value_l (R := R₀) (z := B₀) (U := Ω₀) names₀.2.1
  obtain_dep ⟨P₀',vp₀⟩ := name_value_l (R := R₀) (z := B₀) (U := Ω₀) names₀.2.2.1
  have nat₀ := (checked_law Z (preserves_zfc_l ord₀ Z gs) e ei ef hw py).1
  have rand₀ := Prefix.read_full_random Z ord₀ gs e hw py names₀ ei ef hb₀ gb₀ va₀ vt₀ vp₀
  refine lifted_digits Z hw py ord gen va vt gb stage vp ι chk inj all enum onto nat random hom
    ?_ ?_ old ord₀ gs va₀ vt₀ gb₀ vp₀ e ce ei ef nat₀ rand₀ j ji jf comm table₀ table xx hn ha hd
    m₀ m ⟨r,gr,ri⟩ ⟨p,gp,pj⟩
  · intro U y u uy yu
    obtain_dep ⟨v,uv,yv⟩ := path.2.2 _ _ uy
    exact hom.function.1.2 _ _ _ yv yu ▸ uv
  intro i y u iy yu s
  obtain_dep ⟨v,l,iv,vl,yl⟩ := path.2.1 _ _ iy
  rw [hom.function.1.2 _ _ _ yu yl,column_hits Z gen va vt gb stage vl]
  change _ ↔ _ ∧ projected M B₀ R₀ q Ω i
  rw [← section_pull Z ord₀ sec gen]
  exact and_congr Iff.rfl ⟨fun h => ⟨v,iv,h⟩,fun ⟨v',iv',h⟩ =>
    (sec.1.1.2 _ _ _ iv' iv) ▸ h⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
