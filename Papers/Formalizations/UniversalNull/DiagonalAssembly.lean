import Formalizations.UniversalNull.MergedImages
import Formalizations.UniversalNull.DiagonalTwins
import Formalizations.UniversalNull.PairedSerial
import Formalizations.UniversalNull.LocalOrder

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

include named tables sys in
theoremₛ shared_images (hs : M.mem s D₀) (ht : M.mem t D₀) (he : M.mem e D₀)
    (es : ent e s S) (et : ent e t S) (copy : M.IsSetBijectionFromTo pairs G s t)
    (iso : ∀ p q x y, ent p x G → ent q y G → (ent p q R ↔ ent x y R))
    (same : ∀ p x, ent p x G → ∃ y, M.mem y e ∧ Retains_d M N y p ∧ Retains_d M N y x) :
    ∃ Q, TwinProjection_d pairs s t e s R G Q ∧ (∀ p, M.mem p s → ent p p Q) ∧
      ¬ Fork_d M s s R Q := by
  obtain ⟨_,_,apart⟩ := index_cover Z tables.domain tables.bij tables.hit
  apply diagonal_twins Z sys hs he copy iso
  · intro p hp
    obtain_dep ⟨x,_,px⟩ := copy.1.1.2.2 _ hp
    obtain_dep ⟨y,hy,yp,_⟩ := same _ _ px
    exact ⟨y,hy,fun m hm => (retained_order apart named tables.total he hs es hp hy yp hm).trans
      (at_owner apart sys.self named tables.total he hm hy).symm⟩
  intro p x px m hm
  obtain_dep ⟨y,hy,yp,yx⟩ := same _ _ px
  exact (retained_order apart named tables.total he hs es (copy.1.1.input_mem_of_pairMember px)
    hy yp hm).trans (retained_order apart named tables.total he ht et
    (copy.1.1.output_mem_of_pairMember px) hy yx hm).symm

variable (si : ent i s K) (tj : ent j t K)
    (src : Placed_d pairs c u Λ i d Y θ r₁ E v h W)
    (dst : Placed_d pairs c u Λ j d X θ r₀ E v h W)

include book tables si src named sys in
theoremₛ layout_unit (ok : Printable_d pairs w a k θ E v h) :
    ∃ b, M.mem b s ∧ ∀ p, M.mem p s → ent p b R := by
  obtain_dep ⟨_,sub,⟨m,me,ma⟩,_,_,A,T,z,f,_,alg,num,_⟩ := ok
  obtain_dep ⟨_,stage,_⟩ := placed_top Z book src sub alg num
  obtain_dep ⟨Φ,tag,_⟩ := present_stage Z tables.domain tables.hit tables.order si stage
  have im := ((book.2.2.2 _ _ _ _ _ _ _ _ _ src).2.1 _).mpr ⟨ma,me⟩
  obtain_dep ⟨x,hx,_⟩ := serial_exists Z tables.domain tables.bij tables.hit si ma im
  obtain_dep ⟨b,hb,top⟩ := tagged_unit Z alg tag hx
  obtain ⟨_,_,apart⟩ := index_cover Z tables.domain tables.bij tables.hit
  have hs := tables.bij.1.1.output_mem_of_pairMember si
  exact ⟨b,hb,fun p hp => (at_owner apart sys.self named tables.total hs hp hb).mpr (top _ hp)⟩

include col book tables si tj src dst named sys ser in
theoremₛ diagonal_assembly (okK : M.IsOrdinal k) (ok : Printable_d pairs w a k θ E v h)
    (be : ent b e K) (bs : ent b i Δ) (bt : ent b j Δ)
    (ext : Placed_d pairs c u Λ b d₀ U η r E v g W)
    (join : M.IsUnionOfTwo U X Y) (together : MergedTags_d M E h r₀ r₁ r g) :
    ∃ G Q l, ent e s S ∧ ent e t S ∧ TwinProjection_d pairs s t e s R G Q ∧
      SerialCopy_d M s R G F ∧ Cond_order_d M s R s ∧ M.mem l s ∧
      (∀ p, M.mem p s → ent p l R) ∧ ent l l Q ∧ ¬ Fork_d M s s R Q := by
  obtain_dep ⟨G,copy,serial,iso,coords⟩ := serial_bijection Z book tables named sys ser si tj src dst
  have es := (tables.steps _ _ _ _ be si).mpr bs
  have et := (tables.steps _ _ _ _ be tj).mpr bt
  have mem {m n} (mn : ent m n K) := tables.bij.1.1.output_mem_of_pairMember mn
  obtain_dep ⟨Q,tw,id,none⟩ := shared_images Z tables named sys (mem si) (mem tj) (mem be)
    es et copy iso (by
      intro p x px
      obtain_dep ⟨_,pm,xm⟩ := coords _ _ px
      exact common_serial Z book tables si tj src dst be ext join together
        (copy.1.1.input_mem_of_pairMember px) (copy.1.1.output_mem_of_pairMember px) pm xm)
  obtain_dep ⟨l,hl,top⟩ := layout_unit Z book tables named sys si src ok
  exact ⟨G,Q,l,es,et,tw,serial,owner_order Z col book tables sys okK si,hl,top,id _ hl,none⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
