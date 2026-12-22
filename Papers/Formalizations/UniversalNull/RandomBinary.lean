import Formalizations.UniversalNull.HalfDensity
import Formalizations.UniversalNull.RandomOrder

/-! A binary union of full random conditions is again a condition.
Every strengthening meets at least one of its two terms. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}
variable {A₀ B₀ A₁ B₁ R₀ R₁ U₀ U₁ V₀ V₁ X₀ X₁ Y₀ Y₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
variable (random : Full_d pairs w P A T)
include random

theoremₛ apart_null (hs : M.mem s A) (ht : M.mem t A) (apart : ¬ Cmp_d M A T A s t)
    (cut : ∀ x, M.mem x X ↔ M.mem x s ∧ M.mem x t) : Null_d pairs w P X := by
  apply Classical.byContradiction
  intro ne
  have hx := random.2.1.2.2.2.2 s hs t ht X cut ne
  have law := random.2.1.2.2.2.1 X hx
  exact apart ⟨X,⟨hx,Insertion.proper Z hx,(law s hs).mpr fun x h => ((cut x).mp h).1⟩,
    (law t ht).mpr fun x h => ((cut x).mp h).2⟩

include hw in
theoremₛ random_binary (hs : M.mem s A) (ht : M.mem t A) :
    ∃ u, M.mem u A ∧ (∀ x, M.mem x u ↔ M.mem x s ∨ M.mem x t) ∧
      ∀ v, M.mem v A → ent v u T → Cmp_d M A T A v s ∨ Cmp_d M A T A v t := by
  have py := random.2.1.1
  obtainₛ I,pair := ⟪{s,t}⟫
  obtainₛ u,un := ⟪s ∪ t⟫
  have count := ZF.finite_countable_l pairs zf hw (Guardrail.finite_pair Z hw pair)
  have mu : Meas_d pairs w P u := by
    apply meas_union Z hw py count
    · intro x hx
      rcases (pair x).mp hx with rfl|rfl
      · exact ((random.1 _).mp hs).1
      exact ((random.1 _).mp ht).1
    intro x
    refine (un x).trans ⟨fun h => h.elim (fun h => ⟨s,(pair s).mpr (.inl rfl),h⟩)
      (fun h => ⟨t,(pair t).mpr (.inr rfl),h⟩),?_⟩
    rintro ⟨y,hy,xy⟩
    rcases (pair y).mp hy with rfl|rfl
    · exact .inl xy
    exact .inr xy
  have hu := (random.1 u).mpr ⟨mu,fun e => ((random.1 s).mp hs).2
    (null_sub Z e (fun x h => (un x).mpr (.inl h)))⟩
  refine ⟨u,hu,un,?_⟩
  intro v hv vu
  by_cases a : Cmp_d M A T A v s
  · exact .inl a
  right
  apply Classical.byContradiction
  intro b
  obtainₛ X,xs := ⟪x ∈ v | x ∈ s⟫
  obtainₛ Y,xt := ⟪x ∈ v | x ∈ t⟫
  obtainₛ J,pair' := ⟪{X,Y}⟫
  apply ((random.1 v).mp hv).2
  apply countable_union Z hw py (ZF.finite_countable_l pairs zf hw (Guardrail.finite_pair Z hw pair'))
  · intro z hz
    rcases (pair' z).mp hz with rfl|rfl
    · exact apart_null Z random hv hs a xs
    exact apart_null Z random hv ht b xt
  intro x hx
  rcases (un x).mp (((random.2.1.2.2.2.1 v hv u hu).mp vu) x hx) with left|right
  · exact ⟨X,(pair' X).mpr (.inl rfl),(xs x).mpr ⟨hx,left⟩⟩
  exact ⟨Y,(pair' Y).mpr (.inr rfl),(xt x).mpr ⟨hx,right⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
