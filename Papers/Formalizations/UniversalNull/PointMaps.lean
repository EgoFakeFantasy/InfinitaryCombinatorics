import Formalizations.UniversalNull.ClosedProjection
import YesMetaZFC.Model.Forcing.Boolean.DensePushExtension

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
open Forest Insertion Samples

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate PointMap_d / pointMap_m (C S A R a h) in M using I₀ :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(h,C,A) ∧ dmap_at_sat_l(C,S,C,A,R,A,h,a)⟫

variable (oa : Cond_order_d M A R A) (roof : ∀ x, M.mem x A → ent x a R)

include oa roof in
theoremₛ point_map_iff :
    PointMap_d pairs C S A R a h ↔ fn h C A ∧ Dmap_d C S C A R A h := by
  apply and_congr_right
  intro fh
  constructor
  · intro q
    refine ⟨q.total,?_,q.functional,q.mono,q.compat,
      fun x hx nx => q.dense x ⟨hx,nx,roof x hx⟩⟩
    intro p x px
    obtain ⟨hp,np,hx,nx⟩ := q.domain _ _ px
    exact ⟨⟨hp,np⟩,hx,nx⟩
  intro q
  exact ⟨q.regular_l oa,q.functional,fun _ _ h => ⟨(q.domain _ _ h).2.1,(q.domain _ _ h).2.2,
    roof _ (q.domain _ _ h).2.1⟩,fun _ r => q.dense _ r.1 r.2.1⟩

include oa in
theoremₛ compose_dense (first : Dmap_d C S C D V D F) (next : Dmap_d D V D A R A G)
    (join : ∀ p y, ent p y h ↔ ∃ x, ent p x F ∧ ent x y G) :
    Dmap_d C S C A R A h := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro p hp np
    obtain_dep ⟨x,px⟩ := first.total _ hp np
    have hx := (first.domain _ _ px).2
    obtain_dep ⟨y,xy⟩ := next.total _ hx.1 hx.2
    exact ⟨y,(join _ _).mpr ⟨x,px,xy⟩⟩
  · intro p y py
    obtain_dep ⟨x,px,xy⟩ := (join _ _).mp py
    exact ⟨(first.domain _ _ px).1,(next.domain _ _ xy).2⟩
  · intro p u v pu pv
    obtain_dep ⟨x,px,xu⟩ := (join _ _).mp pu
    obtain_dep ⟨y,py,yv⟩ := (join _ _).mp pv
    obtain rfl := first.functional _ _ _ px py
    exact next.functional _ _ _ xu yv
  · intro p q u v pu qv pq
    obtain_dep ⟨x,px,xu⟩ := (join _ _).mp pu
    obtain_dep ⟨y,qy,yv⟩ := (join _ _).mp qv
    exact next.mono _ _ _ _ xu yv (first.mono _ _ _ _ px qy pq)
  · intro p q u v pu qv cmp
    obtain_dep ⟨x,px,xu⟩ := (join _ _).mp pu
    obtain_dep ⟨y,qy,yv⟩ := (join _ _).mp qv
    exact first.compat _ _ _ _ px qy (next.compat _ _ _ _ xu yv cmp)
  intro a ha na
  obtain_dep ⟨y,b,yb,ba⟩ := next.dense _ ha na
  have hy := (next.domain _ _ yb).1
  obtain_dep ⟨p,x,px,xy⟩ := first.dense _ hy.1 hy.2
  have hx := (first.domain _ _ px).2
  obtain_dep ⟨d,xd⟩ := next.total _ hx.1 hx.2
  exact ⟨p,d,(join _ _).mpr ⟨x,px,xd⟩,oa.trans _ _ _ (next.domain _ _ xd).2.1
    (next.domain _ _ yb).2.1 ha (next.mono _ _ _ _ xd yb xy) ba⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
