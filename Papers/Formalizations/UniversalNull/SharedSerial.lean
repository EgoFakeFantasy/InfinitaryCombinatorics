import Formalizations.UniversalNull.FirstPetal
import Formalizations.UniversalNull.LayoutArrows

/-! The overlap of the two supports can name only identical serials in the lower algebra at the first petal mark. -/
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
variable (od : M.IsOrdinal δ) (oq : M.IsOrdinal q)
    (cut : ∀ z, (M.mem z q ∧ M.mem z X) ↔ (M.mem z δ ∧ M.mem z Y))
    (left : Or_subset_rank_d pairs X θ r₀) (right : Or_subset_rank_d pairs Y θ r₁)
    (low : M.MemberSubset X δ)
    (dc : M.mem δ c) (qd : M.mem q δ) (yc : M.MemberSubset Y c)
    (fits : FitsMarks_d M u θ E v h B L)
    (ok : Printable_d pairs w a k θ E v h)
    (first : FirstPetal_d M B r₀ r₁ q δ m α β)

variable (M : Structure.{u}) in
set_predicate SharedSerial_d / sharedSerial_m (E h r₀ r₁ m L) in M :=
  ⟪∀ γ n l, entry_sat_l(γ,n,r₀) → entry_sat_l(γ,l,r₁) →
    n ∈ m ∧ Formula.satisfies_extensionalEq_iff_eq(n,l) ∧
    ∀ p ∈ E, ∀ t ∈ E, entry_sat_l(p,n,h) → entry_sat_l(t,l,h) →
      Formula.satisfies_extensionalEq_iff_eq(p,t) ∧ entry_sat_l(m,p,L)⟫

include oc cut left right low dc qd fits ok first in
theoremₛ shared_serial : SharedSerial_d M E h r₀ r₁ m L := by
  intro γ n l gn gl
  have gd := low _ (left.2.1.1.1.input_mem_of_pairMember gn)
  have od := oc.mem dc
  have gq := ((cut _).mpr ⟨gd,right.2.1.1.1.input_mem_of_pairMember gl⟩).1
  obtain rfl := common_position Z od (od.mem qd) cut left right gd gn gl
  have ha := low _ (left.2.1.1.1.input_mem_of_pairMember first.2.1)
  have ga := before_gap Z oc (oc.transitive _ dc _ qd) gq (oc.transitive _ dc _ ha) first.2.2.2.1
  have nm := (rank_order Z left gn first.2.1).mpr ga
  exact ⟨nm,rfl,fun p hp t ht pn tn =>
    ⟨ok.2.2.2.2.1 p hp t ht n (left.2.1.1.1.output_mem_of_pairMember gn) pn tn,
      fits.2.2 _ first.1 _ nm p hp pn⟩⟩

theoremₛ common_image (same : SharedSerial_d M E h r₀ r₁ m L)
    (num : TaggedTop_d pairs E v A T z f)
    (lval : TagValue_d M r₀ h f γ x) (rval : TagValue_d M r₁ h f γ y) :
    x = y ∧ ∃ p, ent m p L ∧ ent p x f := by
  obtain_dep ⟨p,n,px,pn,gn⟩ := lval
  obtain_dep ⟨t,l,ty,tl,gl⟩ := rval
  obtain ⟨rfl,mp⟩ := (same _ _ _ gn gl).2.2 p (num.1.1.input_mem_of_pairMember px)
    t (num.1.1.input_mem_of_pairMember ty) pn tl
  exact ⟨num.1.1.1.2 _ _ _ px ty,p,mp,px⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
