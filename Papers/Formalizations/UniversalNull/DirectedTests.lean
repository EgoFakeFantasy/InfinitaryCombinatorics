import Formalizations.UniversalNull.PriceRestriction
import Formalizations.UniversalNull.Preservation
import Formalizations.UniversalNull.AntichainSums

/-! Directed joins and differences are the only infinitary and finite closure rules used to compare conditional probabilities. -/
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
open BooleanZF Compression Birth Samples RandomInput
variable (hw : M.IsOmega w) (alg : Cba_d pairs B S z)
local_alias "meetB" => Meet_d pairs B S
local_alias "negB" => fun x => Imp_d pairs B S x z
local_alias "supB" => Bsup_d pairs B S

variable (M : Structure.{u}) in
set_predicate Rising_d / rising_m (I S) in M :=
  ⟪∀ x ∈ I, ∀ y ∈ I, ∃ d ∈ I, entry_sat_l(x,d,S) ∧ entry_sat_l(y,d,S)⟫

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate BooleanDynkin_d / booleanDynkin_m (B S z P) in M using Λ :=
  ⟪P ⊆ B ∧ (∀ t, BooleanZF.bsup_sat_l(B,S,B,t) → t ∈ P) ∧
    (∀ x ∈ P, ∀ y ∈ P, entry_sat_l(y,x,S) → ∀ n d, BooleanZF.imp_sat_l(B,S,y,z,n) →
      BooleanZF.meet_sat_d(B,S,x,n,d) → d ∈ P) ∧
    ∀ I, I ⊆ P → rising_sat_l(I,S) → ∀ t, BooleanZF.bsup_sat_l(B,S,I,t) → t ∈ P⟫

include alg in
theoremₛ cap_directed (ha : M.mem a B) (sub : M.MemberSubset I B) (dir : Rising_d M I S)
    (sup : supB I x) (ax : meetB x a u) :
    ∃ J, (∀ v, M.mem v J ↔ ∃ y, M.mem y I ∧ meetB y a v) ∧ Rising_d M J S ∧ supB J u := by
  obtainₛ J,cut := ⟪v ∈ B | ∃ y ∈ I, BooleanZF.meet_sat_d(B,S,y,a,v)⟫ using pairs
  have read v : M.mem v J ↔ ∃ y, M.mem y I ∧ meetB y a v :=
    (cut v).trans ⟨And.right,fun ⟨y,h,m⟩ => ⟨m.1,y,h,m⟩⟩
  have aa := alg.order.refl a ha
  refine ⟨J,read,?_,ax.1,?_,?_⟩
  · intro v hv w hw
    obtain_dep ⟨y,hy,m⟩ := (read v).mp hv
    obtain_dep ⟨d,hd,p⟩ := (read w).mp hw
    obtain_dep ⟨e,he,ye,de⟩ := dir _ hy _ hd
    obtain_dep ⟨t,q⟩ := alg.meet _ _ (sub _ he) ha
    exact ⟨t,(read t).mpr ⟨e,he,q⟩,
      m.mono_l pairs alg.order (sub _ hy) ha (sub _ he) ha q ye aa,
      p.mono_l pairs alg.order (sub _ hd) ha (sub _ he) ha q de aa⟩
  · intro v hv
    obtain_dep ⟨y,hy,m⟩ := (read v).mp hv
    exact m.mono_l pairs alg.order (sub _ hy) ha sup.1 ha ax (sup.2.1 _ hy) aa
  intro v hv bound
  obtain_dep ⟨b,imp⟩ := alg.imp _ _ ha hv
  apply (imp.adjoint_l pairs alg.order sup.1 ax).mp
  apply sup.2.2 _ imp.1
  intro y hy
  obtain_dep ⟨t,m⟩ := alg.meet _ _ (sub _ hy) ha
  exact (imp.adjoint_l pairs alg.order (sub _ hy) m).mpr (bound _ ((read _).mpr ⟨y,hy,m⟩))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
