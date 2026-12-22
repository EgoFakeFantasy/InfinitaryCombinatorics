import Formalizations.UniversalNull.MergeTemplate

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
open Forest RandomInput Insertion Samples

section
variable (M : Structure.{u})

/-- W includes the outer list of marked positions B, and L records which
serials are in the lower algebra at each mark. The last component stores
the rest of the diagram. The relation P fixes the permitted payloads and
their numbered top orders independently of the placements of tags. -/
set_predicate DiagramBody_d / diagramBody_m (P W E v B L) in M :=
  ⟪∃ p q t, kpair_sat_l(W,B,p) ∧ kpair_sat_l(p,L,t) ∧ kpair_sat_l(q,E,v) ∧ entry_sat_l(W,q,P)⟫

set_predicate FitsMarks_d / fitsMarks_m (u θ E v h B L) in M :=
  ⟪B ⊆ θ ∧ (∃ p ∈ E, entry_sat_l(p,u,h) ∧ ∀ x ∈ E, entry_sat_l(x,p,v)) ∧
    ∀ j ∈ B, ∀ n ∈ j, ∀ x ∈ E, entry_sat_l(x,n,h) → entry_sat_l(j,x,L)⟫

set_predicate RootMarks_d / rootMarks_m (B r₀ q) in M :=
  ⟪∀ j ∈ B, ∀ α, entry_sat_l(α,j,r₀) → α ∈ q⟫
end

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Decorated_d / decorated_m (w a k u P d) in M using I₀ :=
  ⟪∃ θ E v h W B L, template_sat_l(d,θ,E,v,h,W) ∧ printable_sat_l(w,a,k,θ,E,v,h) ∧
    diagramBody_sat_l(P,W,E,v,B,L) ∧ fitsMarks_sat_l(u,θ,E,v,h,B,L)⟫

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Diagrams_d / diagrams_m (w a k u P Γ D) in M using I₀ :=
  ⟪∀ d, d ∈ D ↔ d ∈ Γ ∧ decorated_sat_l(w,a,k,u,P,d)⟫

theoremₛ body_unique (one : DiagramBody_d M P W E v B L)
    (two : DiagramBody_d M P W E v A T) : B = A ∧ L = T := by
  obtain_dep ⟨p,_,_,wp,pl,_⟩ := one
  obtain_dep ⟨q,_,_,wq,qt,_⟩ := two
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M wp wq
  exact ⟨rfl,(kpair_injective_l M pl qt).1⟩

include Z in
theoremₛ all_diagrams (w a k u P Γ : M.Domain) : ∃ D, Diagrams_d pairs w a k u P Γ D := by
  obtainₛ D,read := ⟪d ∈ Γ | decorated_sat_l(w,a,k,u,P,d)⟫ using pairs
  exact ⟨D,read⟩

variable (family : Diagrams_d pairs w a k u P Γ D)

include family in
theoremₛ decorated_template (hd : M.mem d D) (tp : Template_d M d θ E v h W) :
    M.mem d Γ ∧ Printable_d pairs w a k θ E v h ∧
      ∃ B L, DiagramBody_d M P W E v B L ∧ FitsMarks_d M u θ E v h B L := by
  obtain_dep ⟨dh,_,_,_,_,_,B,L,other,good,body,marks⟩ := (family d).mp hd
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := template_unique tp other
  exact ⟨dh,good,B,L,body,marks⟩

include family in
theoremₛ diagrams_printable :
    ∀ d, M.mem d D → ∀ θ E v h W, Template_d M d θ E v h W → Printable_d pairs w a k θ E v h :=
  fun _ hd _ _ _ _ _ tp => (decorated_template Z family hd tp).2.1

theoremₛ least_rank (empty : ∀ i, ¬ M.mem i u) (hu : M.mem u X)
    (rk : Or_subset_rank_d pairs X θ r) : ent u u r := by
  obtain_dep ⟨n,_,un⟩ := rk.2.1.1.1.2.2 _ hu
  have eq : n = u := by
    apply Z.1.eq_of_same_members
    intro i
    refine ⟨fun hi => ?_,fun h => (empty _ h).elim⟩
    obtain_dep ⟨x,_,xu,_⟩ := (rk.2.2 _ _ un _).mp hi
    exact (empty _ xu).elim
  exact eq ▸ un

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
