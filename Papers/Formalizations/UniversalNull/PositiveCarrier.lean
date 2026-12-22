import Formalizations.UniversalNull.ClosedEmbedding

/-! Inherited positive orders and exact projections between nested subalgebras in a single ambient algebra. -/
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
open BooleanZF Compression Insertion Support
variable {A' B' T' H' V' D' Q' C' U' S' b' c' R' X' Y' z' f' g' h' I' : M.Domain}

section
variable (I₀ : kpair_convention_l.Interpretation M)

set_predicate PositiveCarrier_d / positiveCarrier_m (A T z D V b) in M using I₀ :=
  ⟪positivePart_sat_l(A,T,z,D,V) ∧ Formula.satisfies_isRelation_iff(V) ∧
    b ∈ D ∧ ∀ p ∈ D, entry_sat_l(p,b,V)⟫

set_predicate CutAdjoint_d / cutAdjoint_m (C S D V f) in M using I₀ :=
  ⟪Insertion.projection_sat_l(C,S,D,V,f) ∧ ∃ I, section_sat_l(C,S,D,V,f,I) ∧
    ∀ i x, entry_sat_l(i,x,I) ↔ i ∈ D ∧ Formula.satisfies_extensionalEq_iff_eq(x,i)⟫
end

theoremₛ whole_old (A T z : M.Domain) : Old_d pairs A T z A :=
  ⟨fun _ h => h,fun _ _ _ h => h.1,fun _ _ _ _ _ h => h.1,fun _ _ _ h => h.1⟩

include Z in
theoremₛ complete_identity (alg : Cba_d pairs A T z) :
    ∃ F, Cbh_d pairs A T z A T z F ∧ ∀ x y, ent x y F ↔ M.mem x A ∧ y = x := by
  obtainₛ F,ff,id := ⟪x ∈ A ↦ y ∈ A | y = x⟫ using pairs
  have iso : M.IsSetBijectionFromTo pairs F A A :=
    ⟨⟨ff,fun _ _ _ h g => ((id _ _).mp h).2.symm.trans ((id _ _).mp g).2⟩,
      fun x hx => ⟨x,hx,(id _ _).mpr ⟨hx,rfl⟩⟩⟩
  exact ⟨F,alg.order_iso_l pairs alg.toBoolean_d iso (by
    intro a b x y ax by'
    rw [((id _ _).mp ax).2,((id _ _).mp by').2]),id⟩

variable (alg : Cba_d pairs H T z) (left : Old_d pairs H T z Q)
    (mid : Old_d pairs H T z A) (sub : M.MemberSubset Q A)
    (lo : PositiveCarrier_d pairs Q T z D V b) (hi : PositiveCarrier_d pairs A T z C S c)

include alg left in
theoremₛ positive_carrier (live : ∃ p, M.mem p H ∧ p ≠ z) :
    ∃ D V b, PositiveCarrier_d pairs Q T z D V b := by
  obtain_dep ⟨p,hp,np⟩ := live
  obtain_dep ⟨n,neg⟩ := alg.imp z z alg.bot_mem alg.bot_mem
  have hn := left.2.2.2 _ (closed_algebra Z alg left).bot_mem n neg
  have high x (hx : M.mem x H) : ent x n T := by
    obtain_dep ⟨t,meet⟩ := alg.meet x z hx alg.bot_mem
    exact (neg.adjoint_l pairs alg.order hx meet).mpr ((meet.2 _ meet.1).mp
      (alg.order.refl _ meet.1)).2
  have nz : n ≠ z := fun eq => np (alg.order.antisymm _ _ hp alg.bot_mem
    (eq ▸ high p hp) (alg.bot_le p hp))
  obtainₛ D,pos := ⟪x ∈ Q | ¬ x = z⟫
  obtainₛ V,gr,rule := ⟪x,y ∈ D | entry_sat_l(x,y,T)⟫ using pairs
  have nd := (pos _).mpr ⟨hn,nz⟩
  exact ⟨D,V,n,⟨pos,rule⟩,gr.1,nd,fun x hx =>
    (rule _ _).mpr ⟨hx,nd,high _ (left.1 _ ((pos _).mp hx).1)⟩⟩

include alg left mid sub lo hi in
theoremₛ cut_adjoint : ∃ f, CutAdjoint_d pairs C S D V f := by
  obtain_dep ⟨F,hom,id⟩ := complete_identity Z alg
  have mono x y t (xt : ent x t F) (yt : ent y t F) :=
    ((id _ _).mp xt).2.symm.trans ((id _ _).mp yt).2
  obtain_dep ⟨f,I,⟨pr,sec⟩,read⟩ := closed_section Z alg alg left mid hom mono
    (fun _ _ xy hx => ((id _ _).mp xy).2.symm ▸ sub _ hx) lo.1 hi.1
  exact ⟨f,pr,I,sec,fun i x => (read _ _).trans
    ⟨fun ⟨h,ix⟩ => ⟨h,((id _ _).mp ix).2⟩,
      fun ⟨h,e⟩ => ⟨h,(id _ _).mpr ⟨left.1 _ ((lo.1.1 _).mp h).1,e⟩⟩⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
