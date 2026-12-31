import Formalizations.UniversalNull.KeyPacking
import Formalizations.UniversalNull.KeyBlockStep
import Formalizations.UniversalNull.PackedColumns

/-! Insert a new key in both the full and fixed representations. The same isomorphism carries columns, component actions, earlier sections and the prescribed second factor. -/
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

include hw py cart fam sub onto base' input' grpX fix hi in
theoremₛ extend_cover (small : CompressedBase_d pairs w P F₀ Q' V' z B₀' R₀' b₀' H' Γ₂')
    (cover : BlockCover_d pairs w P X U F₀ Ω z B R Γ Φ Ψ r Y' L' B' R' Γ')
    (fresh : ¬ M.mem i Ω) (add : ∀ k, M.mem k Ω₁ ↔ M.mem k Ω ∨ k = i)
    (append : AppendedColumns_d M Φ Ψ r j Ψ' r')
    (lift : ∀ x y, ent x y Φ' → ent x y j)
    (toY : ∀ x y, ent x y r → M.mem y Y') (hom : Cbh_d pairs Y' L' z D' V' z j) :
    BlockCover_d pairs w P X U F₀ Ω₁ z B R Γ Φ Ψ r' D' V' I' J' Γ₁' := by
  obtain_dep ⟨S,T,C,A,a,G,Γ₄,π,Δ,prev,ps,eq,block,tr⟩ := cover
  obtain_dep ⟨D,V,I,J,Ψ₁,Φ₁,Γ₁,Q,B₀,R₀,b₀,G₂,Γ₂,input,next⟩ :=
    key_step Z enum onto w P X U F F₀ S T z C A a G Γ₄ hw py cart fam grpX sub fix prev i hi
  obtain_dep ⟨g,p,f,path,out,rule,labels,cap⟩ := key_block_step Z hw py cart enum onto
    prev input base' input' grpX small.2.1 hi next small.2.2.1 ps eq block fresh add
  exact ⟨Q,V,B₀,R₀,b₀,G₂,Γ₂,p,f,next,out,labels,cap,traced_step Z hw py cart fam sub enum onto
    prev input path grpX fix hi next append lift (fun _ _ xy => ((rule _ _).mp xy).2) toY hom tr⟩

include hw py cart fam sub onto base grpX fix hi in
theoremₛ packing_insert (old : KeyPacking_d pairs w P X U F₀ z B R b Γ Ω Ω₀)
    (fresh : ¬ M.mem i Ω) (add : ∀ k, M.mem k Ω₁ ↔ M.mem k Ω ∨ k = i)
    (split : BitSplit_d pairs w h l) (last : Channel_d pairs w Ω₂ w i l)
    (route : ∀ a, M.mem a Ω → ∀ f, Channel_d pairs w Ω₂ w a f →
      ∃ g, Channel_d pairs w Ω₀ w a g ∧ Composite_d M g h f) :
    KeyPacking_d pairs w P X U F₀ z B R b Γ Ω₁ Ω₂ := by
  obtain_dep ⟨D,V,Φ,Ψ,Y',L',B',R',b',G',Γ',r,source,prev,iso,bij,mv,tapes,cover⟩ := old
  obtain_dep ⟨D',V',I',J',Ψ',Φ',Γ₁',Q',B₀',R₀',b₀',Γ₂',Γ₂'',input',small⟩ :=
    key_step Z enum onto w P X U F F₀ Y' L' z B' R' b' G' Γ' hw py cart fam grpX sub fix prev i hi
  obtain_dep ⟨c,G₁,raw⟩ := key_raw Z hw py enum onto prev input' hi
  have tmp := input'
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,j,_,leg',_,_,up,col,hom,equ,_⟩ := tmp
  have s := source
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,stage⟩ := s
  obtain_dep ⟨I,J,part⟩ := positive_part Z D V z
  obtain_dep ⟨r',new,bj,pack⟩ := packed_append Z hw py enum onto ⟨Y,L,z,base.1,base.2.1⟩
    stage part split prev.1 prev.2.1 leg' col iso bij
  have lift σ τ (st : ent σ τ Γ₁') : ∃ γ, ent σ γ Γ' ∧ Equivariant_d M j γ τ := by
    obtain_dep ⟨γ,_,sg⟩ := prev.2.2.1.1.2.2 _ (up.1.input_mem_of_pairMember st)
    exact ⟨γ,sg,equ _ _ _ sg st⟩
  refine ⟨D,V,Φ,Ψ,D',V',I',J',c,G₁,Γ₁',r',source,raw,new,bj,
    extend_base_motion Z col iso pack new mv lift,?_,?_⟩
  · exact extend_tapes Z hw py stage split leg' col iso pack new add last route tapes lift
      (fun _ _ st _ _ _ _ => key_event Z hw py enum onto prev input' st)
  exact extend_cover Z hw py cart fam sub enum onto prev input' grpX fix hi small cover fresh add
    (packed_columns Z hw py stage split leg' pack) (fun _ _ px => column_extension Z prev.1 prev.2.1 leg' col px)
    (fun _ _ xy => iso.function.output_mem_of_pairMember xy) hom

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
