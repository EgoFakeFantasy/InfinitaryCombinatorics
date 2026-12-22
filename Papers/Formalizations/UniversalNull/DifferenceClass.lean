import Formalizations.UniversalNull.DynkinAlgebra

/-! Finite part of the Boolean monotone class argument. No closure of the equalizer under directed suprema is needed. -/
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

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate DifferenceClass_d / differenceClass_m (B S z P) in M using Λ :=
  ⟪P ⊆ B ∧ (∀ t, BooleanZF.bsup_sat_l(B,S,B,t) → t ∈ P) ∧
    ∀ x ∈ P, ∀ y ∈ P, entry_sat_l(y,x,S) → ∀ n d, BooleanZF.imp_sat_l(B,S,y,z,n) →
      BooleanZF.meet_sat_d(B,S,x,n,d) → d ∈ P⟫

variable (dy : DifferenceClass_d pairs B S z P)

include hw alg dy in
theoremₛ difference_test (ap : M.mem a P) :
    ∃ H, DifferenceClass_d pairs B S z H ∧
      ∀ x, M.mem x H ↔ M.mem x P ∧ ∀ u, meetB x a u → M.mem u P := by
  obtainₛ H,read := ⟪x ∈ P | ∀ u, BooleanZF.meet_sat_d(B,S,x,a,u) → u ∈ P⟫ using pairs
  have ha := dy.1 _ ap
  refine ⟨H,⟨fun x h => dy.1 _ ((read x).mp h).1,?_,?_⟩,read⟩
  · intro t sup
    refine (read t).mpr ⟨dy.2.1 t sup,?_⟩
    intro u tu
    have eq := (meet_comm_d pairs tu).unique_l pairs alg.order
      (meet_of_le_l pairs alg.order ha sup.1 (sup.2.1 _ ha))
    exact eq.symm ▸ ap
  · intro x xh y yh yx n d yn m
    obtain ⟨xp,xc⟩ := (read x).mp xh
    obtain ⟨yp,yc⟩ := (read y).mp yh
    have hx := dy.1 _ xp
    have hy := dy.1 _ yp
    refine (read _).mpr ⟨dy.2.2 _ xp _ yp yx _ _ yn m,?_⟩
    intro t r
    obtain_dep ⟨u,p⟩ := alg.meet _ _ hx ha
    obtain_dep ⟨v,q⟩ := alg.meet _ _ hy ha
    obtain_dep ⟨l,vn⟩ := alg.imp _ _ q.1 alg.bot_mem
    exact dy.2.2 _ (xc _ p) _ (yc _ q)
      (q.mono_l pairs alg.order hy ha hx ha p yx (alg.order.refl _ ha)) _ _ vn
      (cap_difference Z hw alg ha hx hy yn m r p q vn)

include dy in
theoremₛ difference_hull (sub : M.MemberSubset Q P) :
    ∃ H, DifferenceClass_d pairs B S z H ∧ M.MemberSubset Q H ∧ M.MemberSubset H P ∧
      ∀ D, DifferenceClass_d pairs B S z D → M.MemberSubset Q D → M.MemberSubset H D := by
  obtainₛ H,cut := ⟪x ∈ P | ∀ D, differenceClass_sat_l(B,S,z,D) → Q ⊆ D → x ∈ D⟫ using pairs
  have hp : M.MemberSubset H P := fun _ h => ((cut _).mp h).1
  have min : ∀ D, DifferenceClass_d pairs B S z D → M.MemberSubset Q D → M.MemberSubset H D :=
    fun D d q _ h => ((cut _).mp h).2 D d q
  have get : ∀ x, (∀ D, DifferenceClass_d pairs B S z D → M.MemberSubset Q D → M.mem x D) →
      M.mem x H := fun x a => (cut x).mpr ⟨a _ dy sub,a⟩
  refine ⟨H,⟨fun _ h => dy.1 _ (hp _ h),?_,?_⟩,fun x h => get x (fun _ _ q => q _ h),hp,min⟩
  · exact fun x top => get _ (fun _ d _ => d.2.1 _ top)
  · intro x xh y yh yx n v ny m
    exact get v (fun D d q => d.2.2 _ (min D d q _ xh) _ (min D d q _ yh) yx _ _ ny m)

include hw alg dy in
theoremₛ difference_algebra (sub : M.MemberSubset Q P) (closed : StableMeets_d pairs B S Q) :
    ∃ H, DifferenceClass_d pairs B S z H ∧ StableMeets_d pairs B S H ∧ M.MemberSubset Q H ∧ M.MemberSubset H P := by
  obtain_dep ⟨H,d,qh,hp,min⟩ := difference_hull Z dy sub
  refine ⟨H,d,?_,qh,hp⟩
  have atQ : ∀ a, M.mem a Q → ∀ x, M.mem x H → ∀ v, meetB x a v → M.mem v H := by
    intro a aq x xh v m
    obtain_dep ⟨F,df,read⟩ := difference_test Z hw alg d (qh _ aq)
    have qf : M.MemberSubset Q F := fun y yq => (read _).mpr
      ⟨qh _ yq,fun _ b => qh _ (closed _ yq _ aq _ b)⟩
    exact ((read x).mp (min F df qf _ xh)).2 _ m
  intro x xh y yh v m
  obtain_dep ⟨F,df,read⟩ := difference_test Z hw alg d yh
  have qf : M.MemberSubset Q F := fun a aq => (read _).mpr
    ⟨qh _ aq,fun _ b => atQ _ aq _ yh _ (meet_comm_d pairs b)⟩
  exact ((read x).mp (min F df qf _ xh)).2 _ m

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
