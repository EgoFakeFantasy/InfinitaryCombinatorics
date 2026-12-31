import Formalizations.UniversalNull.FibreBases
import Formalizations.UniversalNull.AlignedCover

/-! Compression at a limit or product follows from its earlier stages. A finite block only needs invariance under key-preserving labels. -/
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
variable {Ω₀ Ω₁ Ω₂ Ω₃ θ : M.Domain} (present : InputPresentation_d pairs w P z B R b D V Φ Ψ)
    (pos : PositivePart_d M D V z I J) (subΩ : M.MemberSubset Ω w)

include hw py onto grpX present pos in
theoremₛ top_compression (ba : Cba_d pairs Y L z) (pp : PositivePart_d M Y L z B R)
    (act : LabelAction_d pairs F₀ Y L G Γ)
    (test : DenseBases_d pairs w P F₀ z B R Γ Ξ ∨ ProductBases_d pairs w P F₀ z B R Γ Δ W Θ) :
    CompressedBase_d pairs w P F₀ Y L z B R b G Γ := by
  obtain_dep ⟨K,H,A,T,t,W₁,C,S,c,f,F,E,k,st⟩ := present
  have bs : BooleanStage_d pairs B R := ⟨Y,L,z,ba,pp⟩
  have hb := st.2.1
  have top := st.2.2.1
  refine ⟨ba,pp,act,K,H,A,T,t,W₁,C,S,c,f,D,V,F,E,k,Ψ,Φ,I,J,st,pos,?_⟩
  rcases test with dense | legs
  · have early r (hr : M.mem r B) := early_labels Z grpX ba pp act hb top dense hr
    exact (compression_limit Z enum onto w P B R b K H z A T t W₁ C S c f D V F E k Ψ Φ I J Ξ Γ
      hw py bs st pos dense.1 early).1
  obtain_dep ⟨⟨Y',L',B',R',b',G',Γ',π,data,ps,eq⟩,idle,dense⟩ := legs
  have side : FixedSide_d M B R b B' R' b' Δ Γ' Γ Θ := by
    refine ⟨dense,fun j s js => ?_⟩
    have hs := idle.1.output_mem_of_pairMember js
    exact ⟨hs,along_labels Z data grpX ba pp act hb top eq ps.2.1
      (.inr ⟨hs,idle.2 _ _ js⟩)⟩
  obtain_dep ⟨a',t',_,K',H',A',T',t₀,W',C',S',c',f',D',V',F',E',k',Ψ',Φ',I',J',old,sm,comp⟩ := data
  exact (compression_product Z enum onto
    w P B R b K H z A T t W₁ C S c f D V F E k Ψ Φ I J
    B' R' b' K' H' A' T' t₀ W' C' S' c' f' D' V' F' E' k' Ψ' Φ' I' J' π Δ Γ' Γ Θ
    hw py bs st pos ⟨Y',L',z,a',t'⟩ old sm ps side comp).1

include hw py cart fam sub onto grpX present pos subΩ in
theoremₛ fibre_compression (ba : Cba_d pairs Y L z) (pp : PositivePart_d M Y L z B R)
    (act : LabelAction_d pairs F₀ Y L G Γ)
    (small : fin Ω) (ne : ∃ i, M.mem i Ω) (keys : KeyTapes_d M w Ω Ω₀)
    (test : DenseBases_d pairs w P F₀ z B R Γ Ξ ∨ ProductBases_d pairs w P F₀ z B R Γ Δ W Θ) :
    CompressedBase_d pairs w P F₀ Y L z B R b G Γ ∧
    ∃ Γ₀, (∀ σ γ, ent σ γ Γ₀ ↔ FixesKeys_d M σ ∧ ent σ γ Γ) ∧
      (∀ σ γ, ent σ γ Γ₀ → ∃ α, Cbh_d pairs D V z D V z α ∧
        M.IsSetBijectionFromTo pairs α D D ∧ PackedMove_d pairs w P Ω Ω₀ Φ Ψ σ γ α) ∧
      ∀ p, M.mem p I → PackedFixed_d pairs w P Ω Ω₀ D V z Φ Ψ Γ₀ p →
        (DenseBases_d pairs w P F₀ z B R Γ Ξ →
          ∃ θ, M.mem θ Ξ ∧ ∃ x, M.mem x I ∧ ent x p V ∧ InLift_d pairs D V z Φ Ψ θ x) ∧
        (ProductBases_d pairs w P F₀ z B R Γ Δ W Θ →
          LiftRectangle_d pairs D V z I Φ Ψ Δ Θ p) := by
  have data := top_compression Z hw py enum onto grpX present pos ba pp act test
  obtain_dep ⟨H,grp,cut,inc⟩ := fibre_group Z cart fam grpX sub
  have sh : M.MemberSubset H F₀ := fun _ h => ((cut _).mp h).1
  obtain_dep ⟨G₀,Γ₀,first,read⟩ := subgroup_base Z data sh inc
  have result := local_by_keys Z hw py cart fam (fun _ h => sub _ (sh _ h)) enum onto first
    (fun _ h => ((cut _).mp h).2) pos present subΩ small ne keys grp
  refine ⟨data,Γ₀,?_,?_,?_⟩
  · intro σ γ
    rw [read,cut]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨act.1.input_mem_of_pairMember h.2,h.1⟩,h.2⟩⟩
  · intro σ γ sg
    obtain_dep ⟨α,hom,bij,move,_⟩ := result.1 _ _ sg
    exact ⟨α,hom,bij,move⟩
  · intro p hp fixed
    obtain ⟨old,rect⟩ := result.2 _ hp fixed
    exact ⟨fun den => old _ (subgroup_dense Z sh inc read den),
      fun legs => rect _ _ _ (subgroup_product Z sh inc read legs)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
