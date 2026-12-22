import Formalizations.UniversalNull.DynkinAlgebra

/-! A monotone class of Boolean events. Adjoin the constant term to a directed image so that the empty supremum is also covered. -/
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
local_alias "cupB" => BooleanZF.Join_d pairs B S

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate NegClosed_d / negClosed_m (B S z P) in M using Λ :=
  ⟪∀ x ∈ P, ∀ n, BooleanZF.imp_sat_l(B,S,x,z,n) → n ∈ P⟫

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate UpField_d / upField_m (B S z P) in M using Λ :=
  ⟪P ⊆ B ∧ (∀ t, BooleanZF.bsup_sat_l(B,S,B,t) → t ∈ P) ∧
    negClosed_sat_l(B,S,z,P) ∧
    ∀ I, I ⊆ P → rising_sat_l(I,S) → ∀ t, BooleanZF.bsup_sat_l(B,S,I,t) → t ∈ P⟫

variable (up : UpField_d pairs B S z P)

include up in
theoremₛ up_hull (sub : M.MemberSubset Q P) :
    ∃ H, UpField_d pairs B S z H ∧ M.MemberSubset Q H ∧ M.MemberSubset H P ∧
      ∀ D, UpField_d pairs B S z D → M.MemberSubset Q D → M.MemberSubset H D := by
  obtainₛ H,cut := ⟪x ∈ P | ∀ D, upField_sat_l(B,S,z,D) → Q ⊆ D → x ∈ D⟫ using pairs
  have hp : M.MemberSubset H P := fun _ h => ((cut _).mp h).1
  have low : ∀ D, UpField_d pairs B S z D → M.MemberSubset Q D → M.MemberSubset H D :=
    fun D d q _ h => ((cut _).mp h).2 D d q
  have get : ∀ x, (∀ D, UpField_d pairs B S z D → M.MemberSubset Q D → M.mem x D) →
      M.mem x H := fun x a => (cut x).mpr ⟨a _ up sub,a⟩
  refine ⟨H,⟨fun _ h => up.1 _ (hp _ h),?_,?_,?_⟩,fun x h => get x (fun _ _ q => q _ h),hp,low⟩
  · exact fun x top => get _ (fun _ d _ => d.2.1 _ top)
  · intro x xh y n
    exact get y (fun D d q => d.2.2.1 _ (low D d q _ xh) _ n)
  intro I ih dir v sup
  exact get v (fun D d q => d.2.2.2 _ (fun _ h => low D d q _ (ih _ h)) dir v sup)

include alg up in
theoremₛ cup_directed (ap : M.mem a P) (sub : M.MemberSubset I B) (dir : Rising_d M I S)
    (sup : supB I x) (ax : cupB x a u)
    (closed : ∀ y, M.mem y I → ∀ v, cupB y a v → M.mem v P) : M.mem u P := by
  obtainₛ J,cut := ⟪v ∈ P | v = a ∨ ∃ y ∈ I, BooleanZF.join_sat_d(B,S,y,a,v)⟫ using pairs
  have aj := (cut a).mpr ⟨ap,.inl rfl⟩
  have ha := up.1 _ ap
  have va : ∀ v, M.mem v J → ent a v S := by
    intro v hv
    obtain ⟨vp,h⟩ := (cut v).mp hv
    rcases h with eq | ⟨y,_,j⟩
    · exact eq.symm ▸ alg.order.refl _ ha
    exact ((j.2 _ j.1).mp (alg.order.refl _ j.1)).2
  apply up.2.2.2 J (fun _ h => ((cut _).mp h).1)
  · intro v hv w hw
    obtain ⟨vp,m⟩ := (cut v).mp hv
    obtain ⟨wp,n⟩ := (cut w).mp hw
    rcases m with rfl | ⟨y,hy,j⟩
    · exact ⟨_,hw,va _ hw,alg.order.refl _ (up.1 _ wp)⟩
    rcases n with rfl | ⟨d,hd,k⟩
    · exact ⟨_,hv,alg.order.refl _ j.1,va _ hv⟩
    obtain_dep ⟨e,he,ye,de⟩ := dir _ hy _ hd
    obtain_dep ⟨t,p⟩ := binary_join Z alg (sub _ he) ha
    obtain ⟨et,at'⟩ := (p.2 _ p.1).mp (alg.order.refl _ p.1)
    exact ⟨t,(cut t).mpr ⟨closed _ he _ p,.inr ⟨_,he,p⟩⟩,
      (j.2 _ p.1).mpr ⟨alg.order.trans _ _ _ (sub _ hy) (sub _ he) p.1 ye et,at'⟩,
      (k.2 _ p.1).mpr ⟨alg.order.trans _ _ _ (sub _ hd) (sub _ he) p.1 de et,at'⟩⟩
  obtain ⟨xu,au⟩ := (ax.2 _ ax.1).mp (alg.order.refl _ ax.1)
  refine ⟨ax.1,?_,?_⟩
  · intro v hv
    rcases ((cut _).mp hv).2 with rfl | ⟨y,hy,j⟩
    · exact au
    exact (j.2 _ ax.1).mpr ⟨alg.order.trans _ _ _ (sub _ hy) sup.1 ax.1 (sup.2.1 _ hy) xu,au⟩
  intro v hv bd
  refine (ax.2 _ hv).mpr ⟨sup.2.2 _ hv ?_,bd _ aj⟩
  intro y hy
  obtain_dep ⟨t,j⟩ := binary_join Z alg (sub _ hy) ha
  exact ((j.2 _ hv).mp (bd _ ((cut _).mpr ⟨closed _ hy _ j,.inr ⟨_,hy,j⟩⟩))).1

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
