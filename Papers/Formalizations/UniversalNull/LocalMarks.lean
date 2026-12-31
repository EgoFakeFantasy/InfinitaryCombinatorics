import Formalizations.UniversalNull.ComparisonProfiles
import Formalizations.UniversalNull.BoundedCuts

/-! Equality on the generators at each base condition determines every digit up to the intrinsic unit of a mesh, even for probes which vanish on nonzero events. -/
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
variable (reg : Forest.Regular_d M D R K H a₀)
    (hb : M.mem b D) (top₀ : ∀ p, M.mem p D → ent p b R)
    (joint : NamedCharge_d M w D R b B S z v)
    (truth : TruthDigits_d M w D R b v B K T) (ct : ContinuousName Z ord w b B S v)
    (live : ∀ d, M.mem d B → d ≠ z → ∃ p, M.mem p D ∧ ChargeAt_d M D R b v d p)
    (sub : M.MemberSubset Q B) (closed : StableMeets_d pairs B S Q)
    (gen : ∀ H, Old_d pairs B S z H → M.MemberSubset Q H → M.MemberSubset B H)
    (top : ∀ x, Bsup_d pairs B S B x → M.mem x Q)

include hw alg onto part big hi roof nt nu tx ty hx hy sw tests ord reg hb top₀ joint truth ct live sub closed gen top in
theoremₛ local_marks (n i l : Mesh Z hw)
    (mx : Mark_d M T₀ x n.val i.val X) (my : Mark_d M T₁ y n.val l.val Y)
    (yw : ent Y W χ) (meet : Meet_d pairs B S X W d)
    (ne : d ≠ z) : Near i l 1 := by
  have cont := local_continuity Z hw ord reg enum onto hb top₀ joint truth ct
  have eq := local_generators Z hw alg ord cont sub closed gen top meet.1
  obtain_dep ⟨p,hp,hit⟩ := live _ meet.1 ne
  have no := no_local_gap (p := p) Z hw meet.1 ord reg enum onto hb top₀ joint truth eq (n+n+n+n+1+1)
  have reads := comparison_profiles Z hw alg enum onto part big hi roof nt nu tx ty hx hy sw tests
    n i l mx my yw meet
  constructor
  · apply le_of_not_gt
    intro bad
    refine no (probes_bound Z hw alg n ?_) hp hit
    intro a ha
    obtain_dep ⟨σ,J,I,H,F,f,g,pr,pa,tr,ul,pan,cost,pf,pg,same,fix⟩ := reads a ha
    refine ⟨σ,J,I,H,F,g,f,pr,pa,tr,ul,pan,cost,pg,pf,fun y h r s vr vs => ?_,?_⟩
    · have e := same y h s r vs vr
      exact ⟨e.2,e.1⟩
    intro j hj v
    rw [(fix j hj v).1,(fix j hj v).2]
    exact bad
  apply le_of_not_gt
  intro bad
  refine no (probes_bound Z hw alg n ?_) hp hit
  intro a ha
  obtain_dep ⟨σ,J,I,H,F,f,g,pr,pa,tr,ul,pan,cost,pf,pg,same,fix⟩ := reads a ha
  refine ⟨σ,J,I,H,F,f,g,pr,pa,tr,ul,pan,cost,pf,pg,same,?_⟩
  intro j hj v
  rw [(fix j hj v).1,(fix j hj v).2]
  exact bad

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
