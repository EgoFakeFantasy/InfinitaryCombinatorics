import Formalizations.UniversalNull.PrefixChart
import Formalizations.UniversalNull.TableMovement

/-! The complement chart for a table indexed by any finite set. The prescription also works for the empty table and covers the exceptional all-ones sequence. -/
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
open Forest Insertion RandomInput Prefix Support
variable {Ω : M.Domain}
variable (small : fin Ω) (cart : prod X w P) (fam : Family_d pairs w P X F)
    (left : CellRow_d pairs w P Ω Q) (right : CellRow_d pairs w P Ω O)

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate TableChart_d / tableChart_m (w P F O A g) in M using Λ :=
  ⟪(∀ x, x ∈ A ↔ x ∈ P ∧ ¬ ∃ c B, entry_sat_l(c,B,O) ∧ x ∈ B) ∧
    ∃ σ ∈ F, ∃ n U h l, Prefix.unaryAction_sat_l(w,P,σ,h) ∧
      prefixChart_sat_l(w,P,n,w,U,h,l,A,g)⟫

include hw py small cart fam right in
theoremₛ table_chart : ∃ A g, TableChart_d pairs w P F O A g := by
  obtain_dep ⟨n,Q,hn,keys,absent⟩ := table_keys Z hw py small
  obtain_dep ⟨σ,h,l,hs,act,adm,move⟩ := table_permutation Z hw py small cart fam keys right
  obtain_dep ⟨U,cap⟩ := tube Z P n w
  obtainₛ A,cut := ⟪x ∈ P | ¬ ∃ c B, entry_sat_l(c,B,O) ∧ x ∈ B⟫
  have sub := (hw.isOrdinal kp).transitive _ hn
  have pre : Pre_d M P h A U := by
    intro x
    rw [cap]
    constructor
    · rintro ⟨hx,ag⟩
      obtain_dep ⟨y,hy,xy⟩ := act.1.2.2 x hx
      exact ⟨hx,y,(cut _).mpr ⟨hy,fun inside => ((absent _ hx).mp ((move _ _ xy).mpr inside))
        (fun i hi => (ag i hi).mp (sub _ hi))⟩,xy⟩
    rintro ⟨hx,y,hy,xy⟩
    have on' : M.MemberSubset n x := Classical.byContradiction fun off =>
      ((cut _).mp hy).2 ((move _ _ xy).mp ((absent _ hx).mpr off))
    exact ⟨hx,fun i hi => ⟨fun _ => on' _ hi,fun _ => sub _ hi⟩⟩
  obtain_dep ⟨g,chart⟩ := prefix_chart Z hw py hn cap adm pre (fun _ h => ((cut _).mp h).1)
  exact ⟨A,g,cut,σ,hs,n,U,h,l,act,chart⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
