import Formalizations.UniversalNull.StageNotPoint
import Formalizations.UniversalNull.RowReservoir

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

include col book tables cat lab hs ht early in
theoremₛ paired_layout :
    ∃ i j d X Y θ r₀ r₁ E v h W, ent i s K ∧ ent j t K ∧
      Placed_d pairs c u Λ i d Y θ r₁ E v h W ∧ Placed_d pairs c u Λ j d X θ r₀ E v h W ∧
      M.MemberSubset X δ ∧ ∀ x, (M.mem x q ∧ M.mem x X) ↔ M.mem x δ ∧ M.mem x Y := by
  obtain_dep ⟨i,hi,si⟩ := tables.bij.2 _ hs
  obtain_dep ⟨j,hj,tj⟩ := tables.bij.2 _ ht
  obtain_dep ⟨d,Y,θ,r₁,E,v,h,W,p⟩ := (book.1 _).mp hi
  obtain_dep ⟨e,X,η,r₀,E',v',h',W',p'⟩ := (book.1 _).mp hj
  obtain_dep ⟨b,by',db⟩ := p.1
  obtain_dep ⟨b',bx,eb⟩ := p'.1
  obtain ⟨sl,sy⟩ := lab _ _ _ _ si by'
  obtain ⟨tl,tx⟩ := lab _ _ _ _ tj bx
  obtain_dep ⟨_,⟨_,sb,tb⟩,X₀,Y₀,tx',sy',sub,cut⟩ := early
  obtain rfl := cat.label.1.2 _ _ _ sl sb
  obtain rfl := cat.label.1.2 _ _ _ tl tb
  obtain rfl := col.2 _ _ _ db eb
  obtain_dep ⟨_,_,fu⟩ := cat.supports
  obtain rfl := fu.1.2 _ _ _ tx tx'
  obtain rfl := fu.1.2 _ _ _ sy sy'
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := template_unique p.2.2.2.1 p'.2.2.2.1
  exact ⟨i,j,d,X,Y,θ,r₀,r₁,E,v,h,W,si,tj,p,p',sub,cut⟩

include book tables sys named in
theoremₛ layout_order_at (p : Placed_d pairs c u Λ i d Y θ r E v h W)
    (si : ent i s K) (ap : KPair_d M x i m) (bp : KPair_d M y i n) (hx : M.mem x s)
    (hy : M.mem y s) : ent x y R ↔ ent m n v := by
  obtain ⟨_,_,apart⟩ := index_cover Z tables.domain tables.bij tables.hit
  have e := (book.2.2.2 _ _ _ _ _ _ _ _ _ p).1
  exact (at_owner apart sys.self named tables.total (tables.bij.1.1.output_mem_of_pairMember si)
    hx hy).trans (tables.order _ _ _ _ _ _ e ((indexed_point tables.hit si ap).mp hx)
      ((indexed_point tables.hit si bp).mp hy) ap bp)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
