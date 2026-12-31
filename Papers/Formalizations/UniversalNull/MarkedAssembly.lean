import Formalizations.UniversalNull.FirstPetal
import Formalizations.UniversalNull.DiagonalAssembly
import Formalizations.UniversalNull.MountForest
import Formalizations.UniversalNull.UnionIndex

/-! Discharge the branch with no petal marks by constructing the union stage. Any remaining pair has an actual least mark in the two separated petals. -/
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
variable (book : LayoutBook_d pairs a c u Λ I J O H)
    (tables : TableReading pairs a c I J O H Δ B D₀ K V N S R)
    (named : NamedPoints_d M D₀ N)
    (sys : Fibres M B R B D₀ S)
variable (cat : Catalogue pairs a k c B D₀ F L U)
    (ser : ∀ p x, ent p x F ↔ M.mem p B ∧ ∃ i, KPair_d M p i x)
    (lab : ∀ i d b X, ent i d K → KPair_d M i b X → ent d b L ∧ ent d X U)
    (hs : M.mem s D₀) (ht : M.mem t D₀)
    (early : EarlierCopy_d M L U s t δ q)

def AssembledPair (w P B R D S F L U δ s t : M.Domain) : Prop :=
  ∃ e v I G b d, M.mem e D ∧ M.mem v D ∧ ent e s S ∧ ent e t S ∧
    TwinProjection_d pairs s t e v R I G ∧ SerialCopy_d M s R I F ∧
    Cond_order_d M s R s ∧ M.mem b s ∧ (∀ p, M.mem p s → ent p b R) ∧
    M.mem d v ∧ ent b d G ∧ (∀ p, M.mem p v → ent p d R) ∧
    (Fork_d M s v R G → Mounts Z w P B R D S F L U δ s v G b d)

variable (family : Diagrams_d pairs w a k u Ω Γ D)
    (layer : H_d pairs k Γ) (ia : M.IsInfiniteCardinal pairs w a)
    (empty : ∀ x, ¬ M.mem x u) (wk : M.mem w k)
    (add : ∀ i j, TagStep_d pairs c u Ω Λ i j → ent j i Δ)

include hw oc sk col family layer ia empty wk add book tables named sys cat ser lab in
theoremₛ assemble_at_mark
    (marked : ∀ s t δ q, M.mem s D₀ → M.mem t D₀ → M.mem δ c → EarlierCopy_d M L U s t δ q →
      ∀ i j d X Y θ r₀ r₁ E v h W A T m α β, ent i s K → ent j t K →
      Placed_d pairs c u Λ i d Y θ r₁ E v h W → Placed_d pairs c u Λ j d X θ r₀ E v h W →
      M.MemberSubset X δ → (∀ x, (M.mem x q ∧ M.mem x X) ↔ M.mem x δ ∧ M.mem x Y) →
      DiagramBody_d M Ω W E v A T → FitsMarks_d M u θ E v h A T →
      FirstPetal_d M A r₀ r₁ q δ m α β → AssembledPair Z w P B R D₀ S F L U δ s t) :
    Assembles Z w P c B R D₀ S F L U := by
  intro s t δ q hs ht dc early
  obtain_dep ⟨i,j,d,X,Y,θ,r₀,r₁,E,v,h,W,si,tj,src,dst,low,cut⟩ :=
    paired_layout Z col book tables cat lab hs ht early
  obtain_dep ⟨_,_,db⟩ := src.1
  obtain_dep ⟨_,good,A,T,body,fits⟩ :=
    decorated_template Z family (col.1.input_mem_of_pairMember db) src.2.2.2.1
  by_cases root : RootMarks_d M A r₀ q
  · obtain_dep ⟨b,d₀,Y₀,η,r,g,ext,join,together,bi,bj⟩ :=
      union_index Z hw oc sk col family layer ia empty dst src early.1 dc low cut wk body root
    have hb := (book.1 b).mpr ⟨d₀,Y₀,η,r,E,v,g,W,ext⟩
    obtain_dep ⟨e,he,be⟩ := tables.bij.1.1.2.2 _ hb
    obtain_dep ⟨G,Q,l,es,et,tw,serial,os,hl,top,id,none⟩ :=
      diagonal_assembly Z col book tables named sys ser si tj src dst sk.1.1 good be
        (add _ _ bi) (add _ _ bj) ext join together
    exact ⟨e,s,G,Q,l,l,he,hs,es,et,tw,serial,os,hl,top,hl,id,top,fun fork => (none fork).elim⟩
  obtain_dep ⟨m,α,β,first⟩ :=
    first_petal Z oc cut dst.2.2.2.2 src.2.2.2.2 low dc early.1 fits root
  exact marked _ _ _ _ hs ht dc early i j d X Y θ r₀ r₁ E v h W A T m α β
    si tj src dst low cut body fits first

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
