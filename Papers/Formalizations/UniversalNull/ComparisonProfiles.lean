import Formalizations.UniversalNull.PairedMasks
import Formalizations.UniversalNull.PartColumn

/-! Sample the two names on coupled panels. Each vote below a common marked event records both of the prescribed digits. -/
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
open Samples Samples.Pricing Samples.Average Samples.Mesh Birth BooleanZF
open Forest Insertion Samples.Disintegration RandomInput Compression
variable (alg : Cba_d pairs B S z) (ord : Cond_order_d M D R D)
variable {W₂ α₀ β₀ γ₀ α₁ β₁ γ₁ τ₀ τ₁ χ φ Ω : M.Domain}
open Prefix
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (part : PositivePart_d M B S z N O) (big : Cond_order_d M N O N)
    (hi : M.mem b₀ N) (roof : ∀ a, M.mem a N → ent a b₀ O)
    (nt : NamedCharge_d M w N O b₀ A E o t) (nu : NamedCharge_d M w N O b₀ C L c u)
    (tx : PartRead Z w N O b₀ t A B T₀) (ty : PartRead Z w N O b₀ u C B T₁)
    (hx : M.mem x A) (hy : M.mem y C) (sw : Cbh_d pairs B S z B S z χ)
    (tests : HasComparisons_d pairs w B S z T Q D χ A T₀ x C T₁ y)

include hw alg onto part big hi roof nt nu tx ty hx hy sw tests in
theoremₛ comparison_profiles (n i l : Mesh Z hw)
    (mx : Mark_d M T₀ x n.val i.val X) (my : Mark_d M T₁ y n.val l.val Y)
    (yw : ent Y W χ) (meet : Meet_d pairs B S X W d) :
    ∀ a, M.mem a D → ∃ σ J I H F f g, Charge_d pairs w B S z σ ∧ PaysMarks_d M w T a σ ∧
      Trials_d pairs w J I H ∧ FilterZF.Maximal_d (ℳ := M) I H ∧ Panel_d pairs B S z J F ∧
      (∀ y r s, ent y r σ → Limit_d pairs w H F y s → ValueEq_d M r s) ∧
      ∃ pf : Profile_d pairs w J f, ∃ pg : Profile_d pairs w J g,
      (∀ y, M.mem y Q → ∀ r s, CutMean_d pairs r y f H F J w →
        CutMean_d pairs s y g H F J w → ValueEq_d M r s) ∧
      ∀ j, ∀ hj : M.mem j J, Samples.Vote_d M F d j →
        term Z pf n hj = i ∧ term Z pg n hj = l := by
  intro a ha
  obtain_dep ⟨σ,price,pays,flip,same⟩ := tests a ha
  obtain_dep ⟨J,I,H,F,tr,pan,_,ultra,cost⟩ := votes_for_charge Z hw alg.toBoolean_d price
  obtain_dep ⟨G,alt,pass⟩ := project_panel Z alg sw pan
  obtain_dep ⟨f,lhs⟩ := part_column Z hw alg part big hi roof nt enum onto tx hx pan
  obtain_dep ⟨g,rhs⟩ := part_column Z hw alg part big hi roof nu enum onto ty hy alt
  refine ⟨σ,J,I,H,F,f,g,price,pays,tr,ultra,pan,cost,lhs.1,rhs.1,?_,?_⟩
  · intro v vq r s vr vs
    exact same_cuts Z hw alg tr ultra pan price cost hx hy tx.1 ty.1 lhs sw flip alt pass rhs same vq vr vs
  intro j hj vote
  obtain_dep ⟨U,ju,du⟩ := vote
  have xb := mark_mem tx.1 hx n.mem i.mem mx
  have wb := sw.function.output_mem_of_pairMember yw
  obtain ⟨xu,wu⟩ := ((pan.choose_spec.2.2 _ _ ju).2.2.1 _ xb _ wb _ meet).mp du
  exact ⟨term_on_mark Z hw lhs n i mx hj ⟨U,ju,xu⟩,
    term_on_mark Z hw rhs n l my hj ((pass j hj _ _ yw).mpr ⟨U,ju,wu⟩)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
