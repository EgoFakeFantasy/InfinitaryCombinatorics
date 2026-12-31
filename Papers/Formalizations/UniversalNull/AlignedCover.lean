import Formalizations.UniversalNull.AlignedInputs
import Formalizations.UniversalNull.TapeSpanning
import Formalizations.UniversalNull.FinitePacking
import Formalizations.UniversalNull.PackedLocal

/-! All fixedness and range comparisons are independent of the original choice of random presentation. -/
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

variable (cols : SameColumns_d M Φ r Φ' r') (ev : SameColumns_d M Ψ r Ψ' r')

include cols ev in
theoremₛ align_traces (tr : TracesRange_d pairs Y' L' z Φ Ψ r θ Θ Δ) :
    TracesRange_d pairs Y' L' z Φ' Ψ' r' θ Θ Δ := by
  intro N closed read
  refine tr _ closed ⟨?_,?_⟩
  · intro a p x y ap px xy
    obtain_dep ⟨u,pu,uy⟩ := (cols _ _).mp ⟨x,px,xy⟩
    exact read.1 _ _ _ _ ap pu uy
  intro U x y ux xy
  obtain_dep ⟨u,uu,uy⟩ := (ev _ _).mp ⟨x,ux,xy⟩
  exact read.2 _ _ _ uu uy

include cover cols ev in
theoremₛ align_cover : BlockCover_d pairs w P X U F₀ Ω z B R Γ Φ' Ψ' r' Y' L' B' R' Γ' := by
  obtain_dep ⟨Q,V,I,J,c,G₂,Γ₂,π,Δ,small,leg,equ,cap,tr⟩ := cover
  refine ⟨Q,V,I,J,c,G₂,Γ₂,π,Δ,small,leg,equ,cap,?_,?_⟩
  · intro U ds
    obtain_dep ⟨A,dense,law⟩ := tr.1 _ ds
    refine ⟨A,dense,?_⟩
    intro f hf
    obtain_dep ⟨θ,hθ,read⟩ := law _ hf
    exact ⟨θ,hθ,align_traces Z cols ev read⟩
  intro θ W ρ legs
  obtain_dep ⟨f,g,prod,read,side⟩ := tr.2 _ _ _ legs
  refine ⟨f,g,prod,align_traces Z cols ev read,?_⟩
  intro a v y av vy
  obtain_dep ⟨p,x,ap,px,xy⟩ := side _ _ _ av vy
  obtain_dep ⟨u,pu,uy⟩ := (cols _ _).mp ⟨x,px,xy⟩
  exact ⟨p,u,ap,pu,uy⟩

include moves cols in
theoremₛ align_base : MovesBase_d M Γ Φ' r' Γ' := by
  intro σ γ τ sg st p q a b x y pq pa qb ax by'
  obtain_dep ⟨u,pu,ux⟩ := (cols _ _).mpr ⟨a,pa,ax⟩
  obtain_dep ⟨v,qv,vy⟩ := (cols _ _).mpr ⟨b,qb,by'⟩
  exact moves _ _ _ sg st _ _ _ _ _ _ pq pu qv ux vy

include tapes ev in
theoremₛ align_tapes : TapeMoves_d pairs w P Ω Ω₀ Ψ' r' Γ' := by
  rintro σ τ st i hi h ch U W x y cu cw key ⟨A,a,pull,aa,ax⟩ ⟨B,b,pull',bb,by'⟩
  obtain_dep ⟨u,au,ux⟩ := (ev _ _).mpr ⟨a,aa,ax⟩
  obtain_dep ⟨v,bv,vy⟩ := (ev _ _).mpr ⟨b,bb,by'⟩
  exact tapes _ _ st _ hi _ ch _ _ _ _ cu cw key ⟨A,u,pull,au,ux⟩ ⟨B,v,pull',bv,vy⟩

include hw py cart fam sub onto base fix pos present subΩ in
theoremₛ local_by_keys (small : fin Ω) (ne : ∃ i, M.mem i Ω) (keys : KeyTapes_d M w Ω Ω₀)
    (grp : AutGroup_d M X U F₀) : PackedLocal_d pairs w P F₀ z B R Γ Ω Ω₀ D V I Φ Ψ := by
  obtain_dep ⟨A,T,Φ',Ψ',Y',L',B',R',b',G',Γ',r,first,raw,iso,bij,moves,tapes,cover⟩ :=
    packs_keys Z hw py cart fam sub enum onto base grp fix small subΩ ne _ keys
  obtain_dep ⟨s,hom,bs,cells,events⟩ := align_inputs Z hw py enum onto base iso bij first present
  have tmp := present
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,stage⟩ := tmp
  have gen := tape_spanning Z hw py enum onto ⟨Y,L,z,base.1,base.2.1⟩ stage small ne _ keys
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,alg,_⟩ := stage
  exact packed_local Z hw py cart fam sub base fix alg pos raw.1 raw.2.1 hom bs
    (align_cover Z cover cells events) present (align_base moves cells) (align_tapes Z tapes events)
    raw.2.2.1 subΩ gen

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
