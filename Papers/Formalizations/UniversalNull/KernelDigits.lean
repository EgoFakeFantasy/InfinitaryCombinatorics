import Formalizations.UniversalNull.ColumnTrace
import Formalizations.UniversalNull.ProjectedDigits

/-! A lift fixing the fresh random coordinate respects section digits even when the complete homomorphism on the base has a kernel. -/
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
    {Γ : M.Domain → Prop} (gen : Generic_d M B R B Γ)

include hw py src pos cols onto stage table map hom comm idle gen in
theoremₛ kernel_digits (xy : ent x y h) (hn : M.mem n w) (ha : M.mem a w) (hd : M.mem d w)
    (mx : Mark_d M X x n a I) (my : Mark_d M X y n d J)
    (ip : ent I p δ) (pq : ent p q χ) (jr : ent J r δ) (gq : Γ q) (gr : Γ r) :
    (∀ i, M.mem i a → M.mem i d ∨ i = d) ∧ (∀ i, M.mem i d → M.mem i a ∨ i = a) := by
  have st := stage
  obtain_dep ⟨ord,hb,top,reg,_,names,_,_,_,_,_,_,_,_,_,big,_,_,_,_,_,_,read⟩ := st
  have gb := gen.upward _ _ gq hb (top _ (gen.proper _ gq).1)
  obtain_dep ⟨ι,chk,all,inj⟩ := check_map_l ord zf gen gb
  obtain_dep ⟨A',va⟩ := name_value_l (R := R) (z := B) (U := Γ) names.1
  obtain_dep ⟨T',vt⟩ := name_value_l (R := R) (z := B) (U := Γ) names.2.1
  obtain_dep ⟨P',vp⟩ := name_value_l (R := R) (z := B) (U := Γ) names.2.2.1
  have nat := (checked_law Z (preserves_zfc_l ord Z gen) ι inj all hw py).1
  have random := Prefix.read_full_random Z ord gen ι hw py names inj all hb gb va vt vp
  obtain_dep ⟨Ω,gs,trace,e,ce,ei,ef,l,li,lf,same⟩ := kernel_embedding Z src pos src pos map hb top gen gb ι chk
  have gp := (trace _ _ pq).mpr gq
  have gb₀ := gs.upward _ _ gp hb (top _ (gs.proper _ gp).1)
  obtain_dep ⟨A₀',va₀⟩ := name_value_l (R := R) (z := B) (U := Ω) names.1
  obtain_dep ⟨T₀',vt₀⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.1
  obtain_dep ⟨P₀',vp₀⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.2.1
  have nat₀ := (checked_law Z (preserves_zfc_l ord Z gs) e ei ef hw py).1
  have rand₀ := Prefix.read_full_random Z ord gs e hw py names ei ef hb gb₀ va₀ vt₀ vp₀
  refine lifted_digits Z hw py ord gen va vt gb stage vp ι chk inj all enum onto nat random hom
    ?_ ?_ stage ord gs va₀ vt₀ gb₀ vp₀ e ce ei ef nat₀ rand₀ l li lf same table table xy hn ha hd
    mx my ((price_trace Z src pos reg cols gs ip).mpr gp) ((price_trace Z src pos reg cols gen jr).mpr gr)
  · exact fun U y u uy yu => hom.function.1.2 _ _ _ (idle _ _ uy) yu ▸ uy
  intro i v u iv vu s
  have ib := ((read _ _).mp iv).1
  have ij := (cols.2.2.2.2.2 _ ib _).mp iv
  obtain_dep ⟨m,hm,im⟩ := map.function.2.2 _ ((pos.1 _).mp ib).1
  by_cases mz : m = o
  · subst m
    have eq := hom.function.1.2 _ _ _ vu (comm _ _ _ _ im ij cols.2.1.zero)
    rw [eq,trace _ _ im]
    exact iff_of_false (fun ⟨i,_,_,iz,_⟩ => big.2.1 _ iz) (fun h => (old_hit pos gen h.2).2 rfl)
  have mb := (pos.1 _).mpr ⟨hm,mz⟩
  obtain_dep ⟨r,_,mr⟩ := cols.2.1.function.2.2 _ hm
  have mf := (cols.2.2.2.2.2 _ mb _).mpr mr
  rw [hom.function.1.2 _ _ _ vu (comm _ _ _ _ im ij mr),column_hits Z gen va vt gb stage mf,trace _ _ im]

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
