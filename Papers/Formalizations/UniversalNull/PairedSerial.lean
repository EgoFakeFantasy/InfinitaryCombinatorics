import Formalizations.UniversalNull.PairedLayout
import Formalizations.UniversalNull.LabelOverlap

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

variable (si : ent i s K) (tj : ent j t K)
    (src : Placed_d pairs c u Λ i d Y θ r₁ E v h W)
    (dst : Placed_d pairs c u Λ j d X θ r₀ E v h W)

include book tables si tj src dst in
theoremₛ serial_partner (hp : M.mem p s) :
    ∃ y, M.mem y t ∧ ∃ m, KPair_d M p i m ∧ KPair_d M y j m := by
  obtain_dep ⟨m,ma,im,pm⟩ := indexed_serial tables.domain tables.hit si hp
  have me := (((book.2.2.2 _ _ _ _ _ _ _ _ _ src).2.1 _).mp im).2
  have jm := ((book.2.2.2 _ _ _ _ _ _ _ _ _ dst).2.1 m).mpr ⟨ma,me⟩
  obtain_dep ⟨y,hy,ym⟩ := serial_exists Z tables.domain tables.bij tables.hit tj ma jm
  exact ⟨y,hy,m,pm,ym⟩

include book tables si tj src dst sys named ser in
theoremₛ serial_bijection :
    ∃ G, M.IsSetBijectionFromTo pairs G s t ∧ SerialCopy_d M s R G F ∧
      (∀ p q x y, ent p x G → ent q y G → (ent p q R ↔ ent x y R)) ∧
      ∀ p x, ent p x G → ∃ m, KPair_d M p i m ∧ KPair_d M x j m := by
  obtainₛ G,fg,read := ⟪p ∈ s ↦ x ∈ t | x ∈ t ∧ ∃ m, kpair_sat_l(p,i,m) ∧
    kpair_sat_l(x,j,m)⟫ using pairs
  case total => exact fun _ hp => serial_partner Z book tables si tj src dst hp
  case unique =>
    rintro p _ x y ⟨_,m,pm,xm⟩ ⟨_,n,pn,yn⟩
    obtain rfl := (kpair_injective_l M pm pn).2
    exact (pairs).unique xm yn
  have coords p x (px : ent p x G) : ∃ m, KPair_d M p i m ∧ KPair_d M x j m :=
    ((read _ _).mp px).2.2
  have iso p q x y (px : ent p x G) (qy : ent q y G) : ent p q R ↔ ent x y R := by
    obtain_dep ⟨m,pm,xm⟩ := coords _ _ px
    obtain_dep ⟨n,qn,yn⟩ := coords _ _ qy
    exact (layout_order_at Z book tables named sys src si pm qn (fg.input_mem_of_pairMember px)
      (fg.input_mem_of_pairMember qy)).trans (layout_order_at Z book tables named sys dst tj
      xm yn (fg.output_mem_of_pairMember px) (fg.output_mem_of_pairMember qy)).symm
  refine ⟨G,⟨⟨fg,?_⟩,?_⟩,⟨?_,fun p _ q _ x y px qy => (iso _ _ _ _ px qy).mp⟩,iso,coords⟩
  · intro p q x px qx
    obtain_dep ⟨m,pm,xm⟩ := coords _ _ px
    obtain_dep ⟨n,qn,xn⟩ := coords _ _ qx
    obtain rfl := (kpair_injective_l M xm xn).2
    exact (pairs).unique pm qn
  · intro x hx
    obtain_dep ⟨p,hp,m,xm,pm⟩ := serial_partner Z book tables tj si dst src hx
    exact ⟨p,hp,(read _ _).mpr ⟨hp,hx,m,pm,xm⟩⟩
  intro p x px
  obtain_dep ⟨m,pm,xm⟩ := coords _ _ px
  exact ⟨m,(ser _ _).mpr ⟨(indexed_point tables.hit si pm).mp (fg.input_mem_of_pairMember px),i,pm⟩,
    (ser _ _).mpr ⟨(indexed_point tables.hit tj xm).mp (fg.output_mem_of_pairMember px),j,xm⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
