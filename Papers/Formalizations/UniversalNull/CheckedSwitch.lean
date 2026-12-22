import Formalizations.UniversalNull.MappedMoment
import Formalizations.UniversalNull.SwitchedVotes

/-! The digit switch is finitary. It also works for new ultrafilters on the checked algebra. -/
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
open Forest Insertion YesMetaZFC.SetTheory.InnerModel
open Samples Samples.Pricing Samples.Average Samples.Disintegration Birth BooleanZF
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (ι : M.Domain → N₁.Domain)
    (inj : Function.Injective ι) (full : ∀ q v, N₁.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "tar" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l ι inj full (KP.exists_pair kp) Z'.1
local_alias "im" => image_member_l ι inj full
variable (alg : Cba_d pairs B S z) (wb : M.mem W B)
    (tab : Pricing.Table_d M w A B T) (sw : SwitchedTable_d pairs w A B S z W T Q)

include Z Z' inj full tab in
theoremₛ checked_mark_table :
    Pricing.Table_d N₁ (ι w) (ι A) (ι B) (ι T) := by
    intro a ha n hn k hk
    obtain ⟨a,ha₀,rfl⟩ := (full _ _).mp ha
    obtain ⟨n,hn₀,rfl⟩ := (full _ _).mp hn
    obtain ⟨k,hk₀,rfl⟩ := (full _ _).mp hk
    obtain ⟨Y,hy,m,one⟩ := tab _ ha₀ _ hn₀ _ hk₀
    refine ⟨ι Y,(im).mpr hy,(checked_mark Z Z' ι inj full).mpr ⟨Y,m,rfl⟩,?_⟩
    intro W other
    obtain ⟨V,mv,rfl⟩ := (checked_mark Z Z' ι inj full).mp other
    exact congrArg ι (one _ mv)

include hw Z' inj full alg wb in
theoremₛ checked_switch_mark (hb : M.mem X B) (rule : SwitchedMark_d pairs B S z W k X Y) :
    SwitchedMark_d tar (ι B) (ι S) (ι z) (ι W) (ι k) (ι X) (ι Y) := by
  refine ⟨(im).mpr rule.1,?_⟩
  intro U st
  by_cases empty : ∀ i, ¬ M.mem i k
  · obtain_dep ⟨N,nx⟩ := alg.imp X z hb alg.bot_mem
    obtain_dep ⟨D,m⟩ := alg.meet W N wb nx.1
    obtain_dep ⟨V,ny⟩ := alg.imp D z m.1 alg.bot_mem
    have eq : Y = V := by
      apply switch_unique Z hw alg rule
      refine ⟨ny.1,?_⟩
      intro Q st
      rw [st.2.2.2 _ m.1 _ ny,st.2.2.1 _ wb _ nx.1 _ m,st.2.2.2 _ hb _ nx]
      exact ⟨fun h => by simp [h],fun h => by simp [h,empty]⟩
    subst Y
    have no : ∀ i, ¬ N₁.mem i (ι k) := by
      intro i hi
      obtain ⟨j,hj,_⟩ := (full _ _).mp hi
      exact empty j hj
    rw [st.2.2.2 _ ((im).mpr m.1) _ (checked_imp Z Z' ι inj full alg m.1 ny),
      st.2.2.1 _ ((im).mpr wb) _ ((im).mpr nx.1) _ (checked_meet Z Z' ι inj full m),
      st.2.2.2 _ ((im).mpr hb) _ (checked_imp Z Z' ι inj full alg hb nx)]
    exact ⟨fun h => by simp [h],fun h => by simp [h,no]⟩
  obtain_dep ⟨V,m⟩ := alg.meet W X wb hb
  have eq : Y = V := by
    apply switch_unique Z hw alg rule
    refine ⟨m.1,?_⟩
    intro Q st
    rw [st.2.2.1 _ wb _ hb _ m]
    exact ⟨fun h => by simp [h],fun h => by simp [h,empty]⟩
  subst Y
  have live : ¬ ∀ i, ¬ N₁.mem i (ι k) := fun no => empty (fun i h => no _ ((im).mpr h))
  rw [st.2.2.1 _ ((im).mpr wb) _ ((im).mpr hb) _ (checked_meet Z Z' ι inj full m)]
  exact ⟨fun h => by simp [h],fun h => by simp [h,live]⟩

include hw Z' inj full alg wb tab sw in
theoremₛ checked_switch :
    SwitchedTable_d tar (ι w) (ι A) (ι B) (ι S) (ι z) (ι W) (ι T) (ι Q) := by
  refine ⟨checked_mark_table Z Z' ι inj full sw.1,?_⟩
  intro x hx n hn k hk X Y mx my
  obtain ⟨x,hx₁,rfl⟩ := (full _ _).mp hx
  obtain ⟨n,hn₁,rfl⟩ := (full _ _).mp hn
  obtain ⟨k,hk₁,rfl⟩ := (full _ _).mp hk
  obtain ⟨X,mx₁,rfl⟩ := (checked_mark Z Z' ι inj full).mp mx
  obtain ⟨Y,my₁,rfl⟩ := (checked_mark Z Z' ι inj full).mp my
  exact checked_switch_mark Z hw Z' ι inj full alg wb (mark_mem tab hx₁ hn₁ hk₁ mx₁)
    (sw.2 _ hx₁ _ hn₁ _ hk₁ _ _ mx₁ my₁)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
