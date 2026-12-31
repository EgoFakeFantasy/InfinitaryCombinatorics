import Formalizations.UniversalNull.PackedAppend
import Formalizations.UniversalNull.KeyLifting

/-! Carry the original earlier section and second factor through a packed input. Pull back arbitrary complete subalgebras to retain the precise earlier range. -/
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
open Prefix Forest Insertion
open Support
variable (cart : prod X w P) (fam : Family_d pairs w P X F)
variable {Γ Δ Φ Ψ π Γ₁ Γ₂ Δ₁ Δ₂ G₁ G₂ Q₁ Q₂ : M.Domain}
    {f₁ f₂ f₃ g₁ g₂ g₃ h₁ h₂ h₃ : M.Domain}
variable {F₀ B₀ R₀ I₀ J₀ Φ₀ Ψ₀ Γ₀ G₀ : M.Domain}
variable (grp : AutGroup_d M X R F₀) (sub : M.MemberSubset F₀ F)
    (rep : LabelAction_d pairs F₀ Y T G Γ) (alg : BooleanZF.Cba_d pairs Y T o)
open RandomInput BooleanZF
variable {Γ₃ G₃ B₂ R₂ b₂ G₄ Γ₄ S₁ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (base : CompressedBase_d pairs w P F₀ Y L z B R b G Γ)
    (input : KeyInput_d pairs w P F₀ Y L z B R b Γ i D V I J Ψ Φ Γ₁ Q B₀ R₀ b₀ Γ₂)
variable {Y' L' B' R' b' G' Γ' D' V' I' J' Ψ' Φ' Γ₁' Q' B₀' R₀' b₀' Γ₂' H' : M.Domain}
    (base' : CompressedBase_d pairs w P F₀ Y' L' z B' R' b' G' Γ')
    (input' : KeyInput_d pairs w P F₀ Y' L' z B' R' b' Γ' i D' V' I' J' Ψ' Φ' Γ₁' Q' B₀' R₀' b₀' Γ₂')
    (path : InputPath_d pairs D V z Φ Ψ D' V' z Φ' Ψ' Δ g)
variable (grpX : AutGroup_d M X U F₀)
    (sm : PositivePart_d M Q V z B₀ R₀) (sm' : PositivePart_d M Q' V' z B₀' R₀')
open Compression
variable (ff : fn Δ B B') (equ : LabelMap_d M Γ₁ Γ₁' g)
    (inj : ∀ x y t, ent x t g → ent y t g → x = y)
    (rule : ∀ x y, ent x y f ↔ M.mem x B₀ ∧ ent x y g)
variable {Ξ Ξ₁ Ξ₂ Λ Θ Ω : M.Domain}
    (fix : ∀ σ, M.mem σ F₀ → FixesKeys_d M σ) (hi : M.mem i w)
    (next : CompressedBase_d pairs w P F₀ Q V z B₀ R₀ b₀ G₂ Γ₂)
variable {r' ι κ ζ θ θ' ℓ Λ₀ Λ₀' Γ₀' G₀' Θ₁ Λ₁ Ξ' : M.Domain}

section
variable (M : Structure.{u})
set_predicate AppendedColumns_d / appendedColumns_m (Λ₀ Λ r j Ψ' r') in M :=
  ⟪(∀ p x y v, entry_sat_l(p,x,Λ₀) → entry_sat_l(x,y,r) → entry_sat_l(y,v,j) → entry_sat_l(x,v,r')) ∧
    (∀ U x y v, entry_sat_l(U,x,Λ) → entry_sat_l(x,y,r) → entry_sat_l(y,v,j) →
      ∃ W t, entry_sat_l(W,t,Λ) ∧ entry_sat_l(t,v,r')) ∧
    ∀ U v, entry_sat_l(U,v,Ψ') → ∃ W t, entry_sat_l(W,t,Λ) ∧ entry_sat_l(t,v,r')⟫

set_predicate ContainsColumns_d / containsColumns_m (Λ₀ Λ r θ N) in M :=
  ⟪(∀ a p x y, entry_sat_l(a,p,θ) → entry_sat_l(p,x,Λ₀) → entry_sat_l(x,y,r) → y ∈ N) ∧
    ∀ U x y, entry_sat_l(U,x,Λ) → entry_sat_l(x,y,r) → y ∈ N⟫

set_predicate TracesSide_d / tracesSide_m (Λ₀ r θ Θ Δ) in M :=
  ⟪∀ a v y, entry_sat_l(a,v,Θ) → entry_sat_l(v,y,Δ) →
    ∃ p x, entry_sat_l(a,p,θ) ∧ entry_sat_l(p,x,Λ₀) ∧ entry_sat_l(x,y,r)⟫
end

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate TracesRange_d / tracesRange_m (Y L z Λ₀ Ξ r θ Θ Δ) in M using Λ :=
  ⟪∀ N, Compression.old_sat_l(Y,L,z,N) → containsColumns_sat_l(Λ₀,Ξ,r,θ,N) →
    ∀ a v y, entry_sat_l(a,v,Θ) → entry_sat_l(v,y,Δ) → y ∈ N⟫

variable (append : AppendedColumns_d M Λ₀ Λ r j Ψ' r')
    (lift : ∀ x y, ent x y Φ' → ent x y j)
    (mono : ∀ x y, ent x y f → ent x y g)
    (step : TracesSide_d M Λ₀ r θ Θ Δ)

include path lift mono step append in
theoremₛ trace_side_step (read : ∀ a x, ent a x Θ₁ ↔ ∃ s, ent a s Θ ∧ ent s x Φ) :
    TracesSide_d M Λ₀ r' θ Θ₁ f := by
  intro a x v ax xv
  obtain_dep ⟨s,as',sx⟩ := (read _ _).mp ax
  obtain_dep ⟨t,u,st,tu,xu⟩ := path.2.1 _ _ sx
  obtain_dep ⟨p,b,ap,pb,bt⟩ := step _ _ _ as' st
  exact ⟨p,b,ap,pb,path.1.function.1.2 _ _ _ xu (mono _ _ xv) ▸
    append.1 _ _ _ _ pb bt (lift _ _ tu)⟩

include path lift mono append in
theoremₛ trace_range_step (toY : ∀ x y, ent x y r → M.mem y Y')
    (hom : Cbh_d pairs Y' L' z D' V' z j)
    (earlier : TracesRange_d pairs Y' L' z Λ₀ Λ r θ Θ Δ)
    (range : KeyRange_d pairs D V z Φ Ψ B₀ Θ Θ₁) :
    TracesRange_d pairs D' V' z Λ₀ Λ r' θ Θ₁ f := by
  intro N closed contains a x v ax xv
  obtain_dep ⟨N₀,old,test⟩ := complete_preimage Z hom closed
  have prev : ContainsColumns_d M Λ₀ Λ r θ N₀ := by
    constructor
    · intro b p u t bp pu ut
      obtain_dep ⟨s,_,ts⟩ := hom.function.2.2 _ (toY _ _ ut)
      exact (test _ _ ts).mpr (contains.1 _ _ _ _ bp pu (append.1 _ _ _ _ pu ut ts))
    intro U u t Uu ut
    obtain_dep ⟨s,_,ts⟩ := hom.function.2.2 _ (toY _ _ ut)
    obtain_dep ⟨W,t',wt',t's⟩ := append.2.1 _ _ _ _ Uu ut ts
    exact (test _ _ ts).mpr (contains.2 _ _ _ wt' t's)
  obtain_dep ⟨M₀,sub,mem⟩ := complete_preimage Z path.1 closed
  apply (mem _ _ (mono _ _ xv)).mp
  refine ((range _).mp ⟨a,ax⟩).2 M₀ sub ?_ ?_
  · intro b p y bp py'
    obtain_dep ⟨t,u,pt,tu,yu⟩ := path.2.1 _ _ py'
    exact (mem _ _ yu).mpr ((test _ _ (lift _ _ tu)).mp (earlier _ old prev _ _ _ bp pt))
  intro U y uy
  obtain_dep ⟨u,u',yu⟩ := path.2.2 _ _ uy
  obtain_dep ⟨W,t,wt,tu⟩ := append.2.2 _ _ u'
  exact (mem _ _ yu).mpr (contains.2 _ _ _ wt tu)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
