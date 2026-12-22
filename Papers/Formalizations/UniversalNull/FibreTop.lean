import Formalizations.UniversalNull.MergedImages
import Formalizations.UniversalNull.ArrowReadings
import Formalizations.UniversalNull.Truncation

/-! Read algebra elements and all of their ordinal labels in a fibre of the combined forcing. -/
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

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate FibreTop_d / fibreTop_m (V R N i s A T z f r h Φ) in M using I₀ :=
  ⟪taggedTop_sat_l(s,V,A,T,z,Φ) ∧ taggedTop_sat_l(s,R,A,T,z,Φ) ∧
    (∀ p x, entry_sat_l(p,x,Φ) ↔ p ∈ s ∧ ∃ m, kpair_sat_l(p,i,m) ∧ entry_sat_l(m,x,f)) ∧
    ∀ p x, entry_sat_l(p,x,Φ) → ∀ α, entry_sat_l(p,α,N) ↔ tagValue_sat_l(r,h,f,α,x)⟫

variable (ready : ∀ d, M.mem d D → ∀ θ E v h W, Template_d M d θ E v h W →
      Printable_d pairs w a k θ E v h)

include col book tables named sys ready in
theoremₛ fibre_top (si : ent i s K) (real : RealizesTop_d pairs c u Λ i A T z f r h) :
    ∃ Φ, FibreTop_d pairs V R N i s A T z f r h Φ := by
  obtain_dep ⟨alg,d,X,θ,E,v,W,pl,num⟩ := real
  have sub := (printed Z col ready pl).2.1
  obtain_dep ⟨_,stage,_⟩ := placed_top Z book pl sub alg num
  obtain_dep ⟨Φ,tag,read⟩ := present_stage Z tables.domain tables.hit tables.order si stage
  obtain ⟨_,_,apart⟩ := index_cover Z tables.domain tables.bij tables.hit
  have hs := tables.bij.1.1.output_mem_of_pairMember si
  obtain_dep ⟨g,labels,actual⟩ := point_names Z book tables si pl
  refine ⟨Φ,tag,owner_tagged Z named hs tag apart sys.self tables.total,read,?_⟩
  intro p x px α
  obtain_dep ⟨hp,m,pm,mx⟩ := (read _ _).mp px
  rw [actual p m hp pm,labels.2]
  constructor
  · rintro ⟨_,n,mn,an⟩
    exact ⟨m,n,mx,mn,an⟩
  rintro ⟨q,n,qx,qn,an⟩
  obtain rfl := num.1.2 _ _ _ mx qx
  exact ⟨sub _ (num.1.1.input_mem_of_pairMember mx),n,qn,an⟩

include tables named in
theoremₛ fibre_arrow (si : ent i s K) (tj : ent j t K) (step : ent j i Δ)
    (src : FibreTop_d pairs V R N i s A T z f r h Φ)
    (dst : FibreTop_d pairs V R N j t A₀ T₀ o g r₀ h₀ Ψ)
    (hom : BooleanZF.Cbh_d pairs A T z A₀ T₀ o F)
    (inj : ∀ x y p, ent x p F → ent y p F → x = y)
    (keep : KeepsTags_d M r h f r₀ h₀ g F) :
    ShowsBelow_d M R T₀ Ψ Φ F := by
  obtain ⟨_,_,apart⟩ := index_cover Z tables.domain tables.bij tables.hit
  have hs := tables.bij.1.1.output_mem_of_pairMember si
  have ht := tables.bij.1.1.output_mem_of_pairMember tj
  apply shows_arrow Z named ht hs src.1 dst.1 hom inj apart tables.total
    ((tables.steps _ _ _ _ tj si).mpr step)
  intro p x y q px xy qy α pa
  exact (dst.2.2.2 _ _ qy _).mpr (keep _ _ _ ((src.2.2.2 _ _ px _).mp pa) xy)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
