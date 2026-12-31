import Formalizations.UniversalNull.PackedMotion

/-! Change the chosen full random presentation without changing any column or clopen in the target algebra. -/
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
variable {Ω₀ Ω₁ Ω₂ Ω₃ κ₀ κ₁ κ₂ κ₃ ρ₀ ρ₁ G₅ Γ₅ : M.Domain}
variable (algD : Cba_d pairs D V z) (pos : PositivePart_d M D V z I J)
    (dst : Cba_d pairs Y' L' z) (pp : PositivePart_d M Y' L' z B' R')
    (iso : Cbh_d pairs D V z Y' L' z r) (bij : M.IsSetBijectionFromTo pairs r D Y')
    (ps : ProjectSection_d pairs B' R' B₀ R₀ π Δ)
    (cap : KeyBlock_d M w P X U F₀ Ω Γ' B' Δ)
    (cover : BlockCover_d pairs w P X U F₀ Ω z B R Γ Φ Ψ r Y' L' B' R' Γ')
variable (present : InputPresentation_d pairs w P z B R b D V Φ Ψ)
    (moves : MovesBase_d M Γ Φ r Γ') (tapes : TapeMoves_d pairs w P Ω Ω₀ Ψ r Γ')
    (target : LabelAction_d pairs F₀ Y' L' G' Γ') (subΩ : M.MemberSubset Ω w)
    (gen : TapeGenerated_d pairs w P Ω Ω₀ D V z Φ Ψ)
variable (other : InputPresentation_d pairs w P z B R b D' V' Φ' Ψ')

variable (M : Structure.{u}) in
set_predicate SameColumns_d / sameColumns_m (Φ r Φ' r') in M :=
  ⟪∀ p y, (∃ x, entry_sat_l(p,x,Φ) ∧ entry_sat_l(x,y,r)) ↔
    ∃ x, entry_sat_l(p,x,Φ') ∧ entry_sat_l(x,y,r')⟫

theoremₛ same_columns (comp : Composite_d M g r r')
    (forward : ∀ p u, ent p u Φ' → ∃ x, ent p x Φ ∧ ent u x g)
    (back : ∀ p x, ent p x Φ → ∃ u, ent p u Φ' ∧ ent u x g)
    (ff : fn g D' D) : SameColumns_d M Φ r Φ' r' := by
  intro p y
  constructor
  · rintro ⟨x,px,xy⟩
    obtain_dep ⟨u,pu,ux⟩ := back _ _ px
    exact ⟨u,pu,(comp _ _).mpr ⟨x,ux,xy⟩⟩
  rintro ⟨u,pu,uy⟩
  obtain_dep ⟨x,px,ux⟩ := forward _ _ pu
  obtain_dep ⟨v,uv,vy⟩ := (comp _ _).mp uy
  exact ⟨x,px,ff.1.2 _ _ _ uv ux ▸ vy⟩

include hw py onto base iso bij present other in
theoremₛ align_inputs :
    ∃ r', Cbh_d pairs D' V' z Y' L' z r' ∧ M.IsSetBijectionFromTo pairs r' D' Y' ∧
      SameColumns_d M Φ r Φ' r' ∧ SameColumns_d M Ψ r Ψ' r' := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,stage⟩ := present
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,stage'⟩ := other
  obtain_dep ⟨I,J,pos⟩ := positive_part Z D V z
  obtain_dep ⟨I',J',pos'⟩ := positive_part Z D' V' z
  obtain_dep ⟨h,aut,unit⟩ := aut_id_l zf Y L Y
  obtain_dep ⟨Δ,g,path,bg,_,rule⟩ := input_iso Z hw py enum onto stage pos stage' pos'
    base.1 base.2.1 base.1 base.2.1 (complete_motion Z base.1 aut) (aut_bij_l Z.1 (KP.exists_pair kp) aut)
  obtain_dep ⟨s,hom,bs,link⟩ := compose_copy Z path.1 bg iso bij
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cm,cols,_⟩ := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cm',cols',_⟩ := stage'
  have forward p u (pu : ent p u Φ') : ∃ x, ent p x Φ ∧ ent u x g := by
    obtain_dep ⟨q,x,pq,qx,ux⟩ := path.2.1 _ _ pu
    exact ⟨x,((unit _ _).mp ((rule _ _).mp pq).2).2 ▸ qx,ux⟩
  refine ⟨s,hom,bs,same_columns Z link forward ?_ path.1.function,
    same_columns Z link path.2.2 ?_ path.1.function⟩
  · intro p x px
    obtain_dep ⟨u,_,pu⟩ := cols'.2.2 _ (cols.input_mem_of_pairMember px)
    obtain_dep ⟨v,pv,uv⟩ := forward _ _ pu
    exact ⟨u,pu,cols.1.2 _ _ _ pv px ▸ uv⟩
  intro U x ux
  obtain_dep ⟨u,_,uu⟩ := cm'.1 _ (cm.2 _ _ ux).1
  obtain_dep ⟨v,uv,iv⟩ := path.2.2 _ _ uu
  exact ⟨u,uu,(cm.2 _ _ uv).2.2.1 _ ux ▸ iv⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
