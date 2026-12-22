import Formalizations.UniversalNull.FiniteRequirements
import Formalizations.UniversalNull.PartAdjunction

/-! Internal finite avoidance. Keep the residual side event in every Boolean image containing the side and the coordinates already tested. -/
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

variable (M : Structure.{u}) in
set_predicate ImageThrough_d / imageThrough_m (h g x) in M :=
  ⟪∃ y i, entry_sat_l(x,y,h) ∧ entry_sat_l(i,y,g)⟫

section
variable (Λ : kpair_convention_l.Interpretation M)
set_predicate FinitelyFrom_d / finitelyFrom_m (A R o v I y) in M using Λ :=
  ⟪∀ D V z h B S t g, BooleanZF.cba_sat_l(D,V,z) → BooleanZF.cbh_sat_l(A,R,o,D,V,z,h) →
    BooleanZF.cba_sat_l(B,S,t) → BooleanZF.cbh_sat_l(B,S,t,D,V,z,g) →
    imageThrough_sat_l(h,g,v) → (∀ i ∈ I, imageThrough_sat_l(h,g,i)) → imageThrough_sat_l(h,g,y)⟫

set_predicate FiniteResidual_d / finiteResidual_m (A R o x v I) in M using Λ :=
  ⟪∃ y ∈ A, ∃ d, BooleanZF.meet_sat_d(A,R,x,y,d) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(d,o) ∧
    entry_sat_l(y,v,R) ∧ (∀ i ∈ I, BooleanZF.meet_sat_d(A,R,y,i,o)) ∧
    finitelyFrom_sat_l(A,R,o,v,I,y)⟫
end

variable (alg : BooleanZF.Cba_d pairs A R o)
    (hx : M.mem x A) (hv : M.mem v A) (sub : M.MemberSubset I A)

theoremₛ span_subtract
    (neg : BooleanZF.Imp_d pairs A R i o n) (cut : BooleanZF.Meet_d pairs A R y n a)
    (fromK : FinitelyFrom_d pairs A R o v K y)
    (ins : ∀ j, M.mem j L ↔ M.mem j K ∨ j = i) : FinitelyFrom_d pairs A R o v L a := by
  intro D V z h B S t g dst phi src psi gv gl
  obtain_dep ⟨y',u,yy,uy⟩ := fromK _ _ _ _ _ _ _ _ dst phi src psi gv
    (fun j hj => gl _ ((ins _).mpr (.inl hj)))
  obtain_dep ⟨i',b,ii,bi⟩ := gl _ ((ins _).mpr (.inr rfl))
  obtain_dep ⟨m,bm⟩ := src.imp _ _ (psi.function.input_mem_of_pairMember bi) src.bot_mem
  obtain_dep ⟨c,cm⟩ := src.meet _ _ (psi.function.input_mem_of_pairMember uy) bm.1
  obtain_dep ⟨n',_,nn⟩ := phi.function.2.2 _ neg.1
  obtain_dep ⟨a',_,aa⟩ := phi.function.2.2 _ cut.1
  obtain_dep ⟨m',_,mm⟩ := psi.function.2.2 _ bm.1
  obtain_dep ⟨c',_,cc⟩ := psi.function.2.2 _ cm.1
  have eq := (phi.neg _ _ _ _ ii nn neg).unique_l pairs dst.order (psi.neg _ _ _ _ bi mm bm)
  subst m'
  have same := (phi.meet _ _ _ _ _ _ yy nn aa cut).unique_l pairs dst.order
    (psi.meet _ _ _ _ _ _ uy mm cc cm)
  exact ⟨a',c,aa,same.symm ▸ cc⟩

include hw alg hx hv sub in
theoremₛ boolean_avoid (fi : fin I) (m : BooleanZF.Meet_d pairs A R x v d) (nz : d ≠ o)
    (free : ∀ i, M.mem i I → ∀ K, M.MemberSubset K I → ¬ M.mem i K →
      ∀ y, M.mem y A → FinitelyFrom_d pairs A R o v K y →
      ∀ r, BooleanZF.Meet_d pairs A R x y r → r ≠ o → ¬ ent r i R) :
    FiniteResidual_d pairs A R o x v I := by
  obtainₛ U,pow := ⟪𝒫(I)⟫
  obtainₛ H,cut := ⟪K ∈ U | finiteResidual_sat_l(A,R,o,x,v,K)⟫ using pairs
  apply Forest.finite_requirements Z hw fi pow cut
  · intro K empty
    exact ⟨v,hv,d,m,nz,alg.order.refl _ hv,fun i hi => (empty _ hi).elim,
      fun _ _ _ _ _ _ _ _ _ _ _ _ gv _ => gv⟩
  rintro K i L ki hi ⟨y,hy,r,mr,rn,yv,away,span⟩ ins
  by_cases old : M.mem i K
  · have eq := Z.1.eq_of_same_members L K fun j =>
      (ins j).trans ⟨fun h => h.elim id (fun e => e.symm ▸ old),Or.inl⟩
    subst L
    exact ⟨y,hy,r,mr,rn,yv,away,span⟩
  have ha := sub _ hi
  obtain_dep ⟨n,neg⟩ := alg.imp _ _ ha alg.bot_mem
  obtain_dep ⟨a,ya⟩ := alg.meet _ _ hy neg.1
  obtain_dep ⟨b,xb⟩ := alg.meet _ _ hx ya.1
  obtain ⟨ay,an⟩ := BooleanZF.meet_bounds_d pairs alg.order ya
  refine ⟨a,ya.1,b,xb,?_,alg.order.trans _ _ _ ya.1 hy hv ay yv,?_,
    span_subtract Z neg ya span ins⟩
  · intro ez
    apply free _ hi _ ki old _ hy span _ mr rn
    obtain_dep ⟨c,rc⟩ := alg.meet _ _ mr.1 neg.1
    apply (alg.toBoolean_d.neg_test_l pairs mr.1 ha neg rc).mpr
    obtain ⟨cr,cn⟩ := BooleanZF.meet_bounds_d pairs alg.order rc
    obtain ⟨cx,cy⟩ := (mr.2 _ rc.1).mp cr
    have cb := (xb.2 _ rc.1).mpr ⟨cx,(ya.2 _ rc.1).mpr ⟨cy,cn⟩⟩
    exact alg.order.antisymm _ _ rc.1 alg.bot_mem (ez ▸ cb) (alg.bot_le _ rc.1)
  intro j hj
  refine ⟨alg.bot_mem,?_⟩
  intro t ht
  constructor
  · intro toz
    have ja := sub j (((ins _).mp hj).elim (ki j) (fun h => h.symm ▸ hi))
    exact ⟨alg.order.trans _ _ _ ht alg.bot_mem ya.1 toz (alg.bot_le _ ya.1),
      alg.order.trans _ _ _ ht alg.bot_mem ja toz (alg.bot_le _ ja)⟩
  rintro ⟨ta,tj⟩
  rcases (ins _).mp hj with jk|rfl
  · exact ((away _ jk).2 _ ht).mpr ⟨alg.order.trans _ _ _ ht ya.1 hy ta ay,tj⟩
  have eq := alg.toBoolean_d.disjoint_l pairs ha ht neg tj (alg.order.trans _ _ _ ht ya.1 neg.1 ta an)
  rw [eq]
  exact alg.order.refl _ alg.bot_mem

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
