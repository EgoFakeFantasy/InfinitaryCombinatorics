import Formalizations.UniversalNull.DifferenceClass

/-! For each event take a directed family in the equalizer, with exactly the desired supremum. -/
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
set_predicate RefinesPositive_d / refinesPositive_m (B S z Q) in M :=
  ⟪∀ v ∈ B, ¬ Formula.satisfies_extensionalEq_iff_eq(v,z) →
    ∃ u ∈ Q, ¬ Formula.satisfies_extensionalEq_iff_eq(u,z) ∧ entry_sat_l(u,v,S)⟫

variable (dy : DifferenceClass_d pairs B S z P)

include alg dy in
theoremₛ dense_differences (closed : StableMeets_d pairs B S P)
    (dense : RefinesPositive_d M B S z P) (ht : M.mem t B) :
    ∃ J, M.MemberSubset J P ∧ Rising_d M J S ∧ supB J t := by
  have neg : ∀ x, M.mem x P → ∀ n, Imp_d pairs B S x z n → M.mem n P := by
    intro x xp n xn
    obtain_dep ⟨l,top⟩ := alg.sup B (fun _ h => h)
    exact dy.2.2 l (dy.2.1 _ top) x xp (top.2.1 _ (dy.1 _ xp)) _ _ xn
      (meet_comm_d pairs (meet_of_le_l pairs alg.order xn.1 top.1 (top.2.1 _ xn.1)))
  obtainₛ J,cut := ⟪x ∈ P | entry_sat_l(x,t,S)⟫
  have jt : supB J t := by
    refine ⟨ht,fun _ h => ((cut _).mp h).2,?_⟩
    intro y hy bound
    obtain_dep ⟨n,yn⟩ := alg.imp _ _ hy alg.bot_mem
    obtain_dep ⟨d,m⟩ := alg.meet _ _ ht yn.1
    apply (alg.toBoolean_d.neg_test_l pairs ht hy yn m).mpr
    by_contra nz
    obtain_dep ⟨u,up,un,ud⟩ := dense _ m.1 nz
    have hu := dy.1 _ up
    have le := (m.2 _ hu).mp ud
    exact un (alg.toBoolean_d.disjoint_l pairs hy hu yn
      (bound u ((cut _).mpr ⟨up,le.1⟩)) le.2)
  refine ⟨J,fun _ h => ((cut _).mp h).1,?_,jt⟩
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
  exact ⟨_,(cut _).mpr ⟨dp,(j.2 _ ht).mpr ⟨xt,yt⟩⟩,(j.2 _ j.1).mp (alg.order.refl _ j.1)⟩


include hw alg dy in
theoremₛ approximate_inside (sub : M.MemberSubset Q P) (closed : StableMeets_d pairs B S Q)
    (dense : RefinesPositive_d M B S z Q) (ht : M.mem t B) :
    ∃ J, M.MemberSubset J P ∧ Rising_d M J S ∧ supB J t := by
  obtain_dep ⟨H,d,m,qh,hp⟩ := difference_algebra Z hw alg dy sub closed
  have dh : RefinesPositive_d M B S z H := by
    intro v hv nz
    obtain_dep ⟨u,uq,un,uv⟩ := dense _ hv nz
    exact ⟨u,qh _ uq,un,uv⟩
  obtain_dep ⟨J,sub,dir,sup⟩ := dense_differences Z alg d m dh ht
  exact ⟨J,fun _ h => hp _ (sub _ h),dir,sup⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
