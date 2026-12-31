import Formalizations.UniversalNull.CutSerial
import Formalizations.UniversalNull.PriceRestriction
import Formalizations.UniversalNull.LayoutArrows
import Formalizations.UniversalNull.DiagramMarks

/-! Truncation keeps the support and the numbering. Only the active serial domain changes. The restricted charge is still strictly positive. -/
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

include base alg hom inj num thin image ok fits initial price num' in
theoremₛ cut_printing : Printable_d pairs w a k θ F v h ∧ FitsMarks_d M u θ F v h J L := by
  have sub : M.MemberSubset F E := fun _ hp => ((thin _).mp hp).1
  obtain_dep ⟨p,hp,pu,top⟩ := fits.2.1
  have pf := top_at_cut Z base alg hom num thin image hp top
  obtain_dep ⟨τ,pt,_⟩ := restrict_price Z base.toBoolean_d alg.toBoolean_d hom.toBh_d inj price
  refine ⟨⟨ok.1,fun x hx => ok.2.1 x (sub x hx),⟨p,pf,ok.2.1 _ hp⟩,
    fun x hx => ok.2.2.2.1 _ (sub _ hx),
    fun x hx y hy => ok.2.2.2.2.1 _ (sub _ hx) _ (sub _ hy),B,S,o,g,τ,base,num',pt⟩,
    fun j hj => fits.1 j ((initial _).mp hj).1,⟨p,pf,pu,fun x hx => top _ (sub _ hx)⟩,
    fun j hj n hn x hx => fits.2.2 j ((initial _).mp hj).1 n hn x (sub _ hx)⟩

include hom law in
theoremₛ cut_tags (r h : M.Domain) :
    KeepsTags_d M r h g r h f Φ ∧
    ∀ α x y, TagValue_d M r h f α x → ent y x Φ → TagValue_d M r h g α y := by
  constructor
  · rintro α y x ⟨p,n,py,pn,an⟩ yx
    obtain_dep ⟨t,pt,yt⟩ := (law _ _).mp py
    exact ⟨p,n,hom.function.1.2 _ _ _ yt yx ▸ pt,pn,an⟩
  rintro α x y ⟨p,n,px,pn,an⟩ yx
  exact ⟨p,n,(law _ _).mpr ⟨x,px,yx⟩,pn,an⟩

include num image fits in
theoremₛ below_mark (rk : Or_subset_rank_d pairs X θ r) (hm : M.mem m I)
    (am : ent α m r) (ba : M.mem β α) (bx : TagValue_d M r h f β x) :
    ∃ y, ent y x Φ := by
  obtain_dep ⟨p,n,px,pn,bn⟩ := bx
  exact (image _ _ px).mp (fits.2.2 _ hm _ ((rank_order Z rk bn am).mpr ba) _
    (num.1.1.input_mem_of_pairMember px) pn)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
