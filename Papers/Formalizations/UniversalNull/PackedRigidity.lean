import Formalizations.UniversalNull.PackedMotion

/-! The lifted motion exists on the entire packed random algebra. It is uniquely determined among complete Boolean homomorphisms by its action on columns and the single-coordinate clopens. -/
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

include algD dst iso bij in
theoremₛ pull_motion (act : Aut_d M Y' L' Y' τ) :
    ∃ α, Cbh_d pairs D V z D V z α ∧ M.IsSetBijectionFromTo pairs α D D ∧
      ∀ x y a b, ent x a r → ent y b r → (ent x y α ↔ ent a b τ) := by
  obtain_dep ⟨s,hom,bs,rev⟩ := inverse_complete Z algD dst iso bij
  obtain_dep ⟨f,one,bf,left⟩ := compose_copy Z iso bij (complete_motion Z dst act)
    (aut_bij_l Z.1 (KP.exists_pair kp) act)
  obtain_dep ⟨α,hα,bα,right⟩ := compose_copy Z one bf hom bs
  refine ⟨α,hα,bα,fun x y a b xa yb => ?_⟩
  constructor
  · intro xy
    obtain_dep ⟨c,xc,cy⟩ := (right _ _).mp xy
    obtain_dep ⟨d,xd,dc⟩ := (left _ _).mp xc
    have ea := iso.function.1.2 _ _ _ xd xa
    have eb := iso.function.1.2 _ _ _ ((rev _ _).mp cy) yb
    subst d
    subst c
    exact dc
  exact fun ab => (right _ _).mpr ⟨b,(left _ _).mpr ⟨a,xa,ab⟩,(rev _ _).mpr yb⟩

include algD dst iso bij present moves tapes target in
theoremₛ packed_motion (sg : ent σ γ Γ) (st : ent σ τ Γ') :
    ∃ α, Cbh_d pairs D V z D V z α ∧ M.IsSetBijectionFromTo pairs α D D ∧
      PackedMove_d pairs w P Ω Ω₀ Φ Ψ σ γ α ∧ Equivariant_d M r α τ := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,stage⟩ := present
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cm,cols,_⟩ := stage
  obtain_dep ⟨α,hom,bj,read⟩ := pull_motion Z algD dst iso bij (label_aut Z target st)
  refine ⟨α,hom,bj,⟨?_,?_⟩,fun _ _ _ _ xy xa yb => (read _ _ _ _ xa yb).mp xy⟩
  · intro p q x y pq px qy
    obtain_dep ⟨a,_,xa⟩ := iso.function.2.2 _ (cols.output_mem_of_pairMember px)
    obtain_dep ⟨b,_,yb⟩ := iso.function.2.2 _ (cols.output_mem_of_pairMember qy)
    exact (read _ _ _ _ xa yb).mpr (moves _ _ _ sg st _ _ _ _ _ _ pq px qy xa yb)
  intro i hi h ch U W A B x y cu cw ev one two ax by'
  obtain_dep ⟨a,_,xa⟩ := iso.function.2.2 _ (cm.2 _ _ ax).2.1
  obtain_dep ⟨b,_,yb⟩ := iso.function.2.2 _ (cm.2 _ _ by').2.1
  exact (read _ _ _ _ xa yb).mpr
    (tapes _ _ st _ hi _ ch _ _ _ _ cu cw ev ⟨A,x,one,ax,xa⟩ ⟨B,y,two,by',yb⟩)

include hw py cart fam sub base fix algD present subΩ gen in
theoremₛ rigid_move (sg : ent σ γ Γ) (first : Cbh_d pairs D V z D V z f)
    (second : Cbh_d pairs D V z D V z g)
    (one : PackedMove_d pairs w P Ω Ω₀ Φ Ψ σ γ f)
    (two : PackedMove_d pairs w P Ω Ω₀ Φ Ψ σ γ g) : f = g := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,stage⟩ := present
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cm,cols,_⟩ := stage
  obtain_dep ⟨N,closed,read⟩ := complete_equalizer Z algD first second
  have common x y (xy : ent x y f) (xy' : ent x y g) : M.mem x N :=
    (read _).mpr ⟨first.function.input_mem_of_pairMember xy,fun _ xt => first.function.1.2 _ _ _ xy xt ▸ xy'⟩
  have all : M.MemberSubset D N := by
    refine gen _ closed ?_ ?_
    · intro p x px
      obtain_dep ⟨q,hq,pq⟩ := positive_label Z base sg (cols.input_mem_of_pairMember px)
      obtain_dep ⟨y,_,qy⟩ := cols.2.2 _ hq
      exact common _ _ (one.1 _ _ _ _ pq px qy) (two.1 _ _ _ _ pq px qy)
    intro i hi h ch U A x cu pull ax
    obtain_dep ⟨W,cw,key⟩ :=
      push_key_clopen Z hw py cart fam sub fix (subΩ _ hi) (base.2.2.1.1.input_mem_of_pairMember sg) cu
    obtain_dep ⟨B,pull'⟩ := bit_pull Z w P h W
    obtain_dep ⟨y,_,by'⟩ := cm.1 _ (bit_clopen Z hw py ch.1.1 pull' cw)
    exact common _ _ (one.2 _ hi h ch _ _ _ _ _ _ cu cw key pull pull' ax by')
      (two.2 _ hi h ch _ _ _ _ _ _ cu cw key pull pull' ax by')
  have send x y (xy : ent x y f) := ((read _).mp
    (all x (first.function.input_mem_of_pairMember xy))).2 _ xy
  apply first.function.1.1.eq_of_pairMember_iff Z.1 second.function.1.1
  intro x y
  refine ⟨send _ _,fun xy => ?_⟩
  obtain_dep ⟨v,_,xv⟩ := first.function.2.2 _ (second.function.input_mem_of_pairMember xy)
  exact second.function.1.2 _ _ _ (send _ _ xv) xy ▸ xv

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
