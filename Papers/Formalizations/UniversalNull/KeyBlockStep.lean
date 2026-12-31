import Formalizations.UniversalNull.KeyRaw
import Formalizations.UniversalNull.KeyRestriction
import Formalizations.UniversalNull.KeyLifting
import Formalizations.UniversalNull.KeyCapture

/-! Adding an unused key extends a fixed-subalgebra presentation inside the full random tower. The map on fixed positives is the restriction of the very same complete input embedding. -/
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

include hw py cart onto base input base' input' grpX sm' next hi in
theoremₛ key_block_step (down : LabelAction_d pairs F₀ Q' V' H' Γ₂')
    (ps : ProjectSection_d pairs B' R' B R π Δ) (equ : LabelMap_d M Γ Γ' Δ)
    (cap : KeyBlock_d M w P X U F₀ K Γ' B' Δ) (fresh : ¬ M.mem i K)
    (add : ∀ k, M.mem k K₁ ↔ M.mem k K ∨ k = i) :
    ∃ g p f, InputPath_d pairs D V z Φ Ψ D' V' z Φ' Ψ' Δ g ∧
      ProjectSection_d pairs I' J' B₀ R₀ p f ∧
      (∀ x y, ent x y f ↔ M.mem x B₀ ∧ ent x y g) ∧ LabelMap_d M Γ₂ Γ₁' f ∧
      KeyBlock_d M w P X U F₀ K₁ Γ₁' I' f := by
  obtain_dep ⟨g,q,f,path,inj,match',_,leg,rule,eq'⟩ := key_arrow Z hw py cart enum onto
    base input base' input' grpX next.2.1 sm' next.2.2.1 ps equ
  have ran := key_range Z hw py enum onto base input input' path next.2.1 sm' ps.2.1 match' inj rule
  obtain_dep ⟨H,gr,sub,supp,read⟩ := cap
  have old y (hy : M.mem y D') := key_capture Z hw py enum onto base' input' gr sub
    (fun σ hs => supp _ hs i hi fresh) read hy
  have tmp := input'
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,part,_,up,_,_,_,_,_,loc,rest,_⟩ := tmp
  obtain_dep ⟨p,out,eq''⟩ := key_restriction Z input' leg down eq'
  refine ⟨g,p,f,path,out,rule,eq'',?_⟩
  apply block_of_tests Z cart grpX up part out.2.1 _ (fun σ hs => ⟨sub _ hs,supp _ hs⟩) add
  intro y
  rw [ran y]
  constructor
  · rintro ⟨hy,mem⟩
    obtain ⟨yq,nz⟩ := (sm'.1 _).mp hy
    obtain ⟨hd,localF⟩ := (loc _).mp yq
    exact ⟨(part.1 _).mpr ⟨hd,nz⟩,(old _ hd).mp mem,localF⟩
  rintro ⟨hy,seen,localF⟩
  obtain ⟨hd,nz⟩ := (part.1 _).mp hy
  exact ⟨(sm'.1 _).mpr ⟨(loc _).mpr ⟨hd,localF⟩,nz⟩,(old _ hd).mpr seen⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
