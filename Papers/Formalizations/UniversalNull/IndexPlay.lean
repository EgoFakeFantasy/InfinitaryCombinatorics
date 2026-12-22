import Formalizations.UniversalNull.TowerStrategy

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
open Forest RandomInput Insertion
variable {Φ Ψ Λ Φ' Ψ' Λ' Z₀ Z₁ : M.Domain}
variable {Δ W₂ : M.Domain}

section
variable (I₀ : kpair_convention_l.Interpretation M)

set_predicate TowerClosed_d / towerClosed_m (a T V u) in M using I₀ :=
  ⟪∀ i f, Formula.satisfies_isOrdinal_iff(i) → i ⊆ a →
    Formula.satisfies_isFunctionFromTo_iff(f,i,T) →
    (∀ j m, entry_sat_l(j,m,f) → entry_sat_l(m,u,V)) →
    (∀ j l m n, j ∈ l → entry_sat_l(j,m,f) → entry_sat_l(l,n,f) → entry_sat_l(n,m,V)) →
    ∃ m ∈ T, entry_sat_l(m,u,V) ∧ ∀ j n, entry_sat_l(j,n,f) → entry_sat_l(m,n,V)⟫

set_predicate TowersOn_d / towersOn_m (a I Δ) in M using I₀ :=
  ⟪∀ i ∈ I, ∃ T V F u, cond_order_sat_l(T,V,T) ∧
    Formula.satisfies_isFunctionFromTo_iff(F,T,I) ∧ entry_sat_l(u,i,F) ∧ TowerClosed_d(a,T,V,u) ∧
    (∀ m n e g, entry_sat_l(m,e,F) → entry_sat_l(n,g,F) → entry_sat_l(m,n,V) →
      entry_sat_l(e,g,Δ)) ∧
    ∀ m e g, entry_sat_l(m,e,F) → g ∈ I → entry_sat_l(g,e,Δ) →
      ∃ n ∈ T, entry_sat_l(n,g,F) ∧ entry_sat_l(n,m,V)⟫
end

variable (sys : Fibres M B R B D S) (oa : M.IsOrdinal a)
    (inh : ∀ e, M.mem e D → ∃ p, M.mem p e)
    (bij : M.IsSetBijectionFromTo pairs K I D)
    (steps : ∀ i j d e, ent i d K → ent j e K → (ent d e S ↔ ent i j Δ))
    (tower : TowersOn_d pairs a I Δ)

include sys oa inh bij steps tower in
theoremₛ indexed_play (hd : M.mem d D) : ∃ H, Strategy_d pairs D S d a H := by
  obtain_dep ⟨i,hi,id'⟩ := bij.2 _ hd
  obtain_dep ⟨T,V,F,u,ord,ff,ui,closed,mono,lift⟩ := tower i hi
  obtainₛ G,fg,law := ⟪K ∘ F⟫ via ff, bij.1.1
  have ud := (law u d).mpr ⟨ff.input_mem_of_pairMember ui,i,ui,id'⟩
  apply tower_strategy Z sys ord fg ud oa inh closed
  · intro m n e g me ng mn
    obtain_dep ⟨_,j,mj,je⟩ := (law _ _).mp me
    obtain_dep ⟨_,l,nl,lg⟩ := (law _ _).mp ng
    exact (steps _ _ _ _ je lg).mpr (mono _ _ _ _ mj nl mn)
  intro m e g me hg ge
  obtain_dep ⟨_,j,mj,je⟩ := (law _ _).mp me
  obtain_dep ⟨l,hl,lg⟩ := bij.2 _ hg
  obtain_dep ⟨n,hn,nl,nm⟩ := lift _ _ _ mj hl ((steps _ _ _ _ lg je).mp ge)
  exact ⟨n,hn,(law _ _).mpr ⟨hn,l,nl,lg⟩,nm⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
