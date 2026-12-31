import Formalizations.UniversalNull.CutPrinting
import Formalizations.UniversalNull.MergeTemplate

/-! A prefix uses a literal restriction of the original serial domain and outer list. Its code stays in H(k) without increasing the support. -/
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
variable (base : BooleanZF.Cba_d pairs B S o) (alg : BooleanZF.Cba_d pairs A T z)
    (hom : BooleanZF.Cbh_d pairs B S o A T z Φ)
    (inj : ∀ x y t, ent x t Φ → ent y t Φ → x = y)
    (num : TaggedTop_d pairs E v A T z f)
    (thin : ∀ p, M.mem p F ↔ M.mem p E ∧ ent m p L)
    (image : ∀ p x, ent p x f → (ent m p L ↔ ∃ y, ent y x Φ))
variable (ok : Printable_d pairs w a k θ E v h)
    (fits : FitsMarks_d M u θ E v h I L)
    (initial : ∀ j, M.mem j J ↔ M.mem j I ∧ M.mem j m)
    (price : Probability_d pairs w A T z σ)
    (num' : TaggedTop_d pairs F v B S o g)
    (law : ∀ p y, ent p y g ↔ ∃ x, ent p x f ∧ ent y x Φ)
variable (reg : M.IsRegularCardinal pairs k) (wk : M.mem w k)
    (layer : H_d pairs k Γ) (family : Diagrams_d pairs w a k u Ω Γ D)
    (pl : Placed_d pairs c u Λ i d X θ r E v h W)
    (body : DiagramBody_d M Ω W E v I L)

include Z in
theoremₛ prefix_domains (I m E L : M.Domain) :
    ∃ J F, (∀ j, M.mem j J ↔ M.mem j I ∧ M.mem j m) ∧
      ∀ p, M.mem p F ↔ M.mem p E ∧ ent m p L := by
  obtainₛ J,first := ⟪j ∈ I | j ∈ m⟫
  obtainₛ F,sub := ⟪p ∈ E | entry_sat_l(m,p,L)⟫
  exact ⟨J,F,first,sub⟩

include hw reg wk layer body initial in
theoremₛ prefix_payload (wh : M.mem W Γ) (th : M.mem t Γ) :
    ∃ W₀ p, M.mem W₀ Γ ∧ KPair_d M W₀ J p ∧ KPair_d M p L t := by
  obtain_dep ⟨b,_,_,wb,bl,_⟩ := body
  have tr := ZF.h_transitive_l pairs zf layer
  obtain ⟨ih,bh⟩ := pair_components tr wh wb
  have lh := (pair_components tr bh bl).1
  have jh := ZF.h_subsets_l pairs zf reg.isLimitOrdinal layer ih J
    (fun j hj => ((initial j).mp hj).1)
  obtain_dep ⟨p,pl⟩ := (pairs).total L t
  obtain_dep ⟨W₀,wp⟩ := (pairs).total J p
  exact ⟨W₀,p,ZFC.h_kpair_l Z hw reg wk layer wp jh
    (ZFC.h_kpair_l Z hw reg wk layer pl lh th),wp,pl⟩

include hw reg wk layer family col pl thin in
theoremₛ prefix_index (wh : M.mem W₀ Γ) (cut : DiagramBody_d M Ω W₀ F v J L)
    (small : Printable_d pairs w a k θ F v h) (marks : FitsMarks_d M u θ F v h J L) :
    ∃ j e, Placed_d pairs c u Λ j e X θ r F v h W₀ := by
  obtain_dep ⟨_,_,db⟩ := pl.1
  have tp := pl.2.2.2.1
  have dh := ((family d).mp (col.1.input_mem_of_pairMember db)).1
  have tr := ZF.h_transitive_l pairs zf layer
  obtain ⟨eh,vh,_⟩ := template_components Z layer tp dh
  obtain_dep ⟨p,q,b,dp,pq,qb,bw⟩ := tp
  obtain ⟨th,ph⟩ := pair_components tr dh dp
  have qh := (pair_components tr ph pq).2
  have hh := (pair_components tr (pair_components tr qh qb).2 bw).1
  have fh := ZF.h_subsets_l pairs zf reg.isLimitOrdinal layer eh F (fun p hp => ((thin p).mp hp).1)
  obtain_dep ⟨e,te⟩ := template_exists Z θ F v h W₀
  have de := (family _).mpr ⟨template_small Z hw reg wk layer te th fh vh hh wh,
    θ,F,v,h,W₀,J,L,te,small,cut,marks⟩
  obtain_dep ⟨l,_,el⟩ := col.1.2.2 _ de
  obtain_dep ⟨j,jx⟩ := (pairs).total l X
  exact ⟨j,e,⟨l,jx,el⟩,pl.2.1,pl.2.2.1,te,pl.2.2.2.2⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
