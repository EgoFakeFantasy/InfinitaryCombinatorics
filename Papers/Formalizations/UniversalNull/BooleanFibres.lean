import Formalizations.UniversalNull.LocalOrder
import Formalizations.UniversalNull.BooleanArrows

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
variable (en : ∀ d, M.mem d D → ∀ p, M.mem p d → M.mem p B)
    (apart : ∀ d e, M.mem d D → M.mem e D → ∀ p, M.mem p d → M.mem p e → d = e)
    (self : ∀ d, M.mem d D → ent d d S)
    (trans : ∀ f e d, M.mem f D → M.mem e D → M.mem d D → ent f e S → ent e d S → ent f d S)
variable (named : NamedPoints_d M D N) (loc : ∀ p, M.mem p B → ∃ d, M.mem d D ∧ M.mem p d)
    (within : ∀ d, M.mem d D → ∀ p q, M.mem p d → ent p q V → M.mem q d)
    (arrows : ∀ e d, M.mem e D → M.mem d D → ent e d S →
      ∃ X T z Y L o Φ Ψ F, BooleanZF.Cba_d pairs X T z ∧ BooleanZF.Cba_d pairs Y L o ∧
        TaggedTop_d pairs d V X T z Φ ∧ TaggedTop_d pairs e V Y L o Ψ ∧
        BooleanZF.Cbh_d pairs X T z Y L o F ∧
        (∀ x y t, ent x t F → ent y t F → x = y) ∧ PreservesNames_d M N Φ Ψ F)

include en apart self trans named loc within arrows in
theoremₛ boolean_fibres (hd : M.mem d D) (hp : M.mem p d)
    (first : ∀ e, M.mem e D → ent e d S) :
    ∃ R b, Fibres M B R B D S ∧ (∀ x y, ent x y R ↔ PointsBelow_d M D S V N x y) ∧
      M.mem b B ∧ ∀ q, M.mem q B → ent q b R := by
  obtain_dep ⟨R,law⟩ := point_order Z en S V N
  have arr e d (he : M.mem e D) (hd : M.mem d D) (ed : ent e d S) :
      NamedArrow_d M V N e d := by
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,src,dst,left,right,hom,inj,keep⟩ := arrows e d he hd ed
    exact boolean_arrow Z named he hd src dst.toBoolean_d left right hom inj keep
  have order e (he : M.mem e D) : Cond_order_d M e V e := by
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,src,_,left,_⟩ := arrows e e he he (self _ he)
    exact tagged_order Z src left (within _ he)
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,base,_,orig,_⟩ := arrows d d hd hd (self _ hd)
  obtain_dep ⟨b,hb,unit⟩ := tagged_unit Z base orig hp
  refine ⟨R,b,named_fibres Z en apart self trans named law arr order loc,law,en _ hd _ hb,?_⟩
  intro q hq
  obtain_dep ⟨e,he,qe⟩ := loc _ hq
  obtain_dep ⟨X,T,z,Y,L,o,Φ,Ψ,F,src,dst,left,right,hom,inj,keep⟩ :=
    arrows _ _ he hd (first _ he)
  obtain_dep ⟨x,_,bx⟩ := left.1.1.2.2 _ hb
  obtain_dep ⟨r,t,hr,rb,xt,rt⟩ := retained_value Z left right hom inj keep bx
  obtain_dep ⟨y,hy,qy⟩ := right.1.1.2.2 _ qe
  obtain_dep ⟨l,adj⟩ := BooleanZF.Cbh_d.adjoint_value_l pairs zf hom src dst.toBoolean_d hy
  have nz := adj.positive_l pairs src.toBoolean_d dst.toBoolean_d hom.zero (right.2.1 _ _ qy)
  obtain_dep ⟨u,ul⟩ := left.2.2.1 _ adj.2.1 nz
  have lx := (left.2.2.2 _ _ _ _ ul bx).mp (unit _ (left.1.1.input_mem_of_pairMember ul))
  exact (retained_order apart named law he hd (first _ he) hb hr rb qe).mpr
    ((right.2.2.2 _ _ _ _ qy rt).mpr ((adj.2.2 _ _ xt).mpr lx))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
