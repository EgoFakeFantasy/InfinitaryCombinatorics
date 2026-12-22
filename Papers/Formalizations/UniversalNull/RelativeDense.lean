import Formalizations.UniversalNull.PreparationStage
import YesMetaZFC.Model.Forcing.Order.GlobalDense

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
open YesMetaZFC.Model.Forcing
variable {Γ : M.Domain → Prop}
variable (src : Cond_order_d M B R z) (dst : Cond_order_d M D V D)
    (reg : Reg_map_d M B R z D V D F) (gen : Generic_d M B R z Γ)

/-- The external quotient of a regular map at a prescribed filter.
No assumption of a projection function or of initial-segment rows. -/
def CompatibleWith (M : Structure.{u}) (D V F : M.Domain) (Γ : M.Domain → Prop) (x : M.Domain) :=
  M.mem x D ∧ ∀ p, Γ p → ∀ y, Entry_d M p y F → Cmp_d M D V D x y

include reg gen
theoremₛ active_image (gp : Γ p) (px : ent p x F) : CompatibleWith M D V F Γ x := by
  refine ⟨(reg.domain _ _ px).2.2.1,?_⟩
  intro q gq y qy
  obtain_dep ⟨r,gr,rp,rq⟩ := gen.directed p q gp gq
  obtain_dep ⟨u,ru⟩ := reg.total r (gen.proper _ gr).1 (gen.proper _ gr).2
  have hu := (reg.domain _ _ ru).2.2
  exact ⟨u,⟨hu.1,hu.2,reg.mono _ _ _ _ ru px rp⟩,reg.mono _ _ _ _ ru qy rq⟩

include dst in
theoremₛ active_reduction (hx : M.mem x D) (gp : Γ p) (red : Red_d M R D V D F x p) :
    CompatibleWith M D V F Γ x := by
  refine ⟨hx,?_⟩
  intro q gq y qy
  obtain_dep ⟨r,gr,rp,rq⟩ := gen.directed p q gp gq
  obtain_dep ⟨u,ru⟩ := reg.total r (gen.proper _ gr).1 (gen.proper _ gr).2
  obtain_dep ⟨v,vx,vu⟩ := red r u ru rp
  exact ⟨v,vx,dst.trans _ _ _ vx.1 (reg.domain _ _ ru).2.2.1 (reg.domain _ _ qy).2.2.1
    vu (reg.mono _ _ _ _ ru qy rq)⟩

include Z src dst in
theoremₛ relative_dense (hx : CompatibleWith M D V F Γ x) (dense : Dense_set_d M D V D E) :
    ∃ y, CompatibleWith M D V F Γ y ∧ ent y x V ∧ M.mem y E := by
  obtainₛ A,cut := ⟪p ∈ B |
    (∀ u, entry_sat_l(p,u,F) → ¬cmp_sat_l(D,V,D,x,u)) ∨
    ∃ y ∈ E, entry_sat_l(y,x,V) ∧ ∀ q v, entry_sat_l(q,v,F) → entry_sat_l(q,p,R) →
      cmp_sat_l(D,V,D,y,v)⟫
  obtain_dep ⟨b,gb⟩ := gen.inhabited
  obtain_dep ⟨p,gp,hp⟩ := gen.meets b gb A (by
    intro a ha
    by_cases yes : ∃ u, ent a u F ∧ Cmp_d M D V D x u
    · obtain_dep ⟨u,au,t,tx,tu⟩ := yes
      obtain_dep ⟨y,yt,ye⟩ := dense.2 t tx.1 tx.2.1
      have yu := dst.trans _ _ _ yt.1 tx.1 (reg.domain _ _ au).2.2.1 yt.2.2 tu
      obtain_dep ⟨r,hr,nr,red⟩ := reg.reduction y yt.1 yt.2.1 a u au yu
      obtain_dep ⟨v,rv⟩ := reg.total r hr nr
      obtain_dep ⟨s,sy,sv⟩ := red r v rv (src.refl r hr)
      obtain_dep ⟨p,pr,pa⟩ := reg.compat r a v u rv au
        ⟨s,⟨sy.1,sy.2.1,sv⟩,dst.trans _ _ _ sy.1 yt.1 (reg.domain _ _ au).2.2.1 sy.2.2 yu⟩
      refine ⟨p,⟨pr.1,pr.2.1,pa⟩,(cut p).mpr ⟨pr.1,.inr ⟨y,ye,
        dst.trans _ _ _ yt.1 tx.1 hx.1 yt.2.2 tx.2.2,?_⟩⟩⟩
      exact fun q v qv qp => red q v qv (src.trans _ _ _ (reg.domain _ _ qv).1 pr.1 hr qp pr.2.2)
    exact ⟨a,below_refl_l src ha.1 ha.2.1,(cut _).mpr ⟨ha.1,.inl
      (fun u au c => yes ⟨u,au,c⟩)⟩⟩)
  rcases ((cut _).mp hp).2 with no|⟨y,ye,yx,red⟩
  · obtain_dep ⟨u,pu⟩ := reg.total p (gen.proper _ gp).1 (gen.proper _ gp).2
    exact (no u pu (hx.2 p gp u pu)).elim
  exact ⟨y,active_reduction dst reg gen (dense.1 _ ye).1 gp red,yx,ye⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
