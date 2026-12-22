import Formalizations.UniversalNull.LayoutOrder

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
variable (col : M.IsSetInjectionFromTo pairs Λ D k)
variable (idx : ∀ i, M.mem i I ↔ Layout_d pairs c u Λ i)

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate TagList_d / tagList_m (a h r g) in M using I₀ :=
  ⟪Formula.satisfies_isRelation_iff(g) ∧ ∀ x z, entry_sat_l(x,z,g) ↔
    x ∈ a ∧ ∃ j, entry_sat_l(x,j,h) ∧ entry_sat_l(z,j,r)⟫

set_predicate NamesOfLayout_d / namesOfLayout_m (a c u Λ i g) in M using I₀ :=
  ⟪∃ d X θ r E v h W, placed_sat_l(c,u,Λ,i,d,X,θ,r,E,v,h,W) ∧ TagList_d(a,h,r,g)⟫
end

theoremₛ tag_list (a h : M.Domain) (rk : Or_subset_rank_d pairs X θ r) :
    ∃ g, TagList_d pairs a h r g := by
  obtainₛ B,sum := ⟪a ∪ X⟫
  obtainₛ g,gr,law := ⟪x,z ∈ B | x ∈ a ∧ ∃ j, entry_sat_l(x,j,h) ∧ entry_sat_l(z,j,r)⟫ using pairs
  refine ⟨g,?_,fun x z => (law _ _).trans ⟨fun p => p.2.2,?_⟩⟩
  · exact gr.1
  rintro ⟨xa,j,xj,zj⟩
  exact ⟨(sum _).mpr (.inl xa),(sum _).mpr (.inr (rk.2.1.1.1.input_mem_of_pairMember zj)),xa,j,xj,zj⟩

include idx oc col in
theoremₛ layout_names (a : M.Domain) :
    ∃ H S, fn H I S ∧ ∀ i d X θ r E v h W, Placed_d pairs c u Λ i d X θ r E v h W →
      ∀ g, ent i g H → TagList_d pairs a h r g := by
  have total i (hi : M.mem i I) : ∃ g, NamesOfLayout_d pairs a c u Λ i g := by
    obtain_dep ⟨d,X,θ,r,E,v,h,W,p⟩ := (idx i).mp hi
    obtain_dep ⟨g,tg⟩ := tag_list Z a h p.2.2.2.2
    exact ⟨g,d,X,θ,r,E,v,h,W,p,tg⟩
  have uniq i (_hi : M.mem i I) g g' (b : NamesOfLayout_d pairs a c u Λ i g)
      (b' : NamesOfLayout_d pairs a c u Λ i g') : g = g' := by
    obtain_dep ⟨_,_,_,_,_,_,_,_,p,t⟩ := b
    obtain_dep ⟨_,_,_,_,_,_,_,_,p',t'⟩ := b'
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := placed_unique Z oc col p p'
    exact t.1.eq_of_pairMember_iff Z.1 t'.1 (fun x y => (t.2 x y).trans (t'.2 x y).symm)
  obtainₛ S,ran := ⟪i ∈ I ↦ g | namesOfLayout_sat_l(a,c,u,Λ,i,g)⟫
  obtainₛ H,fh,law := ⟪i ∈ I ↦ g ∈ S | namesOfLayout_sat_l(a,c,u,Λ,i,g)⟫ using pairs
  case bound => exact fun i g hi p => (ran _).mpr ⟨i,hi,p⟩
  refine ⟨H,S,fh,?_⟩
  intro i d X θ r E v h W p g ig
  obtain_dep ⟨_,_,_,_,_,_,_,_,p',t'⟩ := ((law _ _).mp ig).2
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := placed_unique Z oc col p p'
  exact t'

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
