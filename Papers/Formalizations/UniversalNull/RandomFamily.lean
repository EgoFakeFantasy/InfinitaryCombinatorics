import Formalizations.UniversalNull.RandomCut
import Formalizations.UniversalNull.PricedColumn
import Formalizations.UniversalNull.FaRandom

/-! The priced random column and all intermediate random algebras use one common random coordinate. -/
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
open Forest Insertion Samples BooleanZF Compression Support
open Samples.Pricing RandomInput
variable {Φ Ψ Λ Φ₁ Ψ₁ Λ₁ Δ y₁ B₁ G₁ H₁ N₁ O₁ ι H' U' D' V' b' q' J' V₂ J₂ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (base : Cba_d pairs U L o) (old : Old_d pairs U L o Q)
    (src : OrderPair_d pairs L o Q U D V b E J c q)
    (one : RandomStage_d pairs w P D V b K B z A T t W C S y f H O G N k Ψ Φ)
    (two : RandomStage_d pairs w P E J c K₁ B₁ z A₁ T₁ t₁ W₁ X R y₁ g H₁ O₁ G₁ N₁ l Ψ₁ Φ₁)
    (hom : Cbh_d pairs U L o H₁ O₁ z ι) (inj : ∀ i j y, ent i y ι → ent j y ι → i = j)
    (read : ∀ i y, ent i y Φ₁ ↔ M.mem i E ∧ ent i y ι)
    (lo : PositivePart_d M H O z a V₂)
    (hi : PositivePart_d M H₁ O₁ z a₁ J₂)
    (st : StableRandom_d pairs w D V b E J q C H O Φ Ψ X H₁ O₁ Φ₁ Ψ₁ z a a₁ F p I)
    (img : ∀ x, M.mem x Y ↔ ∃ i, ent i x F)

theoremₛ generated_mono (sub : M.MemberSubset Q Y)
    (left : IdleGenerated_d pairs E Q Φ₁ H₁ O₁ z Ψ₁ i)
    (right : IdleGenerated_d pairs E Y Φ₁ H₁ O₁ z Ψ₁ j) :
    M.MemberSubset i j :=
  left.2.2.2 _ right.1 (fun _ _ pe pq px => (right.2.1 _ pe _ px).mp (sub _ pq)) right.2.2.1

include Z in
theoremₛ generated_unique (left : IdleGenerated_d pairs E Q Φ₁ H₁ O₁ z Ψ₁ i)
    (right : IdleGenerated_d pairs E Q Φ₁ H₁ O₁ z Ψ₁ j) : i = j :=
  Z.1.eq_of_same_members _ _ fun x => ⟨generated_mono Z (fun _ h => h) left right x,
    generated_mono Z (fun _ h => h) right left x⟩

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate RandomFamily_d / randomFamily_m (w U L o E Φ Ψ H O z ι) in M using I₀ :=
  ⟪(∀ Q, old_sat_l(U,L,o,Q) → ∃ Y, idleGenerated_sat_l(E,Q,Φ,H,O,z,Ψ,Y) ∧
      pathMap_sat_l(w,L,o,Q,U,O,z,Y,H,ι) ∧
      (∀ i x, entry_sat_l(i,x,ι) → i ∈ Q → x ∈ Y) ∧
      (pricesOver_sat_l(w,L,o,Q,U) → pricesOver_sat_l(w,O,z,Y,H))) ∧
    (∀ Y, idleGenerated_sat_l(E,U,Φ,H,O,z,Ψ,Y) → Formula.satisfies_extensionalEq_iff_eq(Y,H)) ∧
    ∀ Q Q' Y Y', Q ⊆ Q' → idleGenerated_sat_l(E,Q,Φ,H,O,z,Ψ,Y) →
      idleGenerated_sat_l(E,Q',Φ,H,O,z,Ψ,Y') → Y ⊆ Y'⟫

include hw py onto base two in
theoremₛ random_family (part : PositiveCarrier_d pairs U L o E J c) :
    ∃ ι, Cbh_d pairs U L o H₁ O₁ z ι ∧
      (∀ i j y, ent i y ι → ent j y ι → i = j) ∧
      (∀ i y, ent i y Φ₁ ↔ M.mem i E ∧ ent i y ι) ∧
      PaidLeg_d pairs w U L o H₁ O₁ z ι ∧ ExtendsPrices_d pairs w U L o H₁ O₁ z ι ∧
      RandomFamily_d pairs w U L o E Φ₁ Ψ₁ H₁ O₁ z ι := by
  obtain_dep ⟨ι,col,h,gen⟩ := trivial_input Z hw py enum onto base part.1 two
  have full := input_columns Z base part.1 two col gen
  have inj := col.1.2
  have stg := two
  obtain_dep ⟨_,_,_,_,_,_,_,_,oc,_,_,_,_,pr,_,reg,big,_,_,_,fr,_⟩ := stg
  have read i x : ent i x Φ₁ ↔ M.mem i E ∧ ent i x ι := by
    refine ⟨?_,fun h => principal_input_column Z base part.1 two col h.1 h.2⟩
    intro ix
    have ie := fr.input_mem_of_pairMember ix
    obtain_dep ⟨y,_,iy⟩ := h.function.2.2 _ ((part.1.1 _).mp ie).1
    exact ⟨ie,fr.1.2 _ _ _ (principal_input_column Z base part.1 two col ie iy) ix ▸ iy⟩
  obtain ⟨leg,ext⟩ := priced_column Z hw base oc pr reg big col part h enum onto
    (random_stage_fa Z hw enum onto two)
  exact ⟨ι,h,inj,read,leg,ext,fun _ old => random_cut Z hw py enum onto base old two h inj read part,
    fun _ gen' => generated_unique Z gen' full,fun _ _ _ _ => generated_mono Z⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
