import Formalizations.UniversalNull.BooleanTests

/-! A Dynkin class containing a meet-closed family contains its generated complete subalgebra. For an arbitrary supremum use all members of the hull below it as a directed family. -/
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
variable (dy : BooleanDynkin_d pairs B S z P) (ha : M.mem a B)

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate StableMeets_d / stableMeets_m (B S Q) in M using Λ :=
  ⟪∀ x ∈ Q, ∀ y ∈ Q, ∀ d, BooleanZF.meet_sat_d(B,S,x,y,d) → d ∈ Q⟫

include alg dy in
theoremₛ dynkin_complete (closed : StableMeets_d pairs B S P) : Old_d pairs B S z P := by
  have neg : ∀ x, M.mem x P → ∀ n, Imp_d pairs B S x z n → M.mem n P := by
    intro x xp n xn
    obtain_dep ⟨t,top⟩ := alg.sup B (fun _ h => h)
    exact dy.2.2.1 t (dy.2.1 _ top) x xp (top.2.1 _ (dy.1 _ xp)) _ _ xn
      (meet_comm_d pairs (meet_of_le_l pairs alg.order xn.1 top.1 (top.2.1 _ xn.1)))
  refine ⟨dy.1,?_,closed,neg⟩
  intro I sub t sup
  obtainₛ J,cut := ⟪x ∈ P | entry_sat_l(x,t,S)⟫
  have jt : supB J t := by
    refine ⟨sup.1,fun _ h => ((cut _).mp h).2,?_⟩
    intro y hy b
    exact sup.2.2 _ hy (fun x h => b x ((cut _).mpr ⟨sub _ h,sup.2.1 _ h⟩))
  refine dy.2.2.2 J (fun _ h => ((cut _).mp h).1) ?_ t jt
  intro x hx y hy
  obtain ⟨xp,xt⟩ := (cut _).mp hx
  obtain ⟨yp,yt⟩ := (cut _).mp hy
  have xb := dy.1 _ xp
  have yb := dy.1 _ yp
  obtain_dep ⟨X,nx⟩ := alg.imp _ _ xb alg.bot_mem
  obtain_dep ⟨Y,ny⟩ := alg.imp _ _ yb alg.bot_mem

  obtain_dep ⟨d,j⟩ := binary_join Z alg xb yb
  obtain_dep ⟨c,nd⟩ := alg.imp _ _ j.1 alg.bot_mem
  obtain_dep ⟨e,ne⟩ := alg.imp _ _ nd.1 alg.bot_mem
  have m := (complement_join Z alg.toBoolean_d xb yb j.1 nx ny nd).mp j
  have cp := closed _ (neg _ xp _ nx) _ (neg _ yp _ ny) _ m
  have dp := neg _ cp _ ne
  obtain rfl := alg.double_neg _ _ _ j.1 nd ne
  exact ⟨_,(cut _).mpr ⟨dp,(j.2 _ sup.1).mpr ⟨xt,yt⟩⟩,(j.2 _ j.1).mp (alg.order.refl _ j.1)⟩

include dy in
theoremₛ dynkin_hull (sub : M.MemberSubset Q P) :
    ∃ H, BooleanDynkin_d pairs B S z H ∧ M.MemberSubset Q H ∧ M.MemberSubset H P ∧
      ∀ D, BooleanDynkin_d pairs B S z D → M.MemberSubset Q D → M.MemberSubset H D := by
  obtainₛ H,cut := ⟪x ∈ P | ∀ D, booleanDynkin_sat_l(B,S,z,D) → Q ⊆ D → x ∈ D⟫ using pairs
  have hp : M.MemberSubset H P := fun _ h => ((cut _).mp h).1
  have min : ∀ D, BooleanDynkin_d pairs B S z D → M.MemberSubset Q D → M.MemberSubset H D :=
    fun D d q _ h => ((cut _).mp h).2 D d q
  have get : ∀ x, (∀ D, BooleanDynkin_d pairs B S z D → M.MemberSubset Q D → M.mem x D) →
      M.mem x H := fun x a => (cut x).mpr ⟨a _ dy sub,a⟩
  refine ⟨H,⟨fun _ h => dy.1 _ (hp _ h),?_,?_,?_⟩,fun x h => get x (fun _ _ q => q _ h),hp,min⟩
  · exact fun x top => get _ (fun _ d _ => d.2.1 _ top)
  · intro x xh y yh yx n v ny m
    exact get v (fun D d q => d.2.2.1 _ (min D d q _ xh) _ (min D d q _ yh) yx _ _ ny m)
  intro I ih dir v sup
  exact get v (fun D d q => d.2.2.2 _ (fun _ h => min D d q _ (ih _ h)) dir v sup)

include hw alg dy in
theoremₛ dynkin_algebra (sub : M.MemberSubset Q P) (closed : StableMeets_d pairs B S Q) :
    ∃ H, Old_d pairs B S z H ∧ M.MemberSubset Q H ∧ M.MemberSubset H P := by
  obtain_dep ⟨H,d,qh,hp,min⟩ := dynkin_hull Z dy sub
  refine ⟨H,dynkin_complete Z alg d ?_,qh,hp⟩
  have atQ : ∀ a, M.mem a Q → ∀ x, M.mem x H → ∀ v, meetB x a v → M.mem v H := by
    intro a aq x xh v m
    obtain_dep ⟨F,df,read⟩ := dynkin_test Z hw alg d (qh _ aq)
    have qf : M.MemberSubset Q F := fun y yq => (read _).mpr
      ⟨qh _ yq,fun _ b => qh _ (closed _ yq _ aq _ b)⟩
    exact ((read x).mp (min F df qf _ xh)).2 _ m
  intro x xh y yh v m
  obtain_dep ⟨F,df,read⟩ := dynkin_test Z hw alg d yh
  have qf : M.MemberSubset Q F := fun a aq => (read _).mpr
    ⟨qh _ aq,fun _ b => atQ _ aq _ yh _ (meet_comm_d pairs b)⟩
  exact ((read x).mp (min F df qf _ xh)).2 _ m

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
