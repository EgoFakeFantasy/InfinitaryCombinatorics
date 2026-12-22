import Formalizations.UniversalNull.FibreOrbit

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
open Forest Insertion
open Support
variable {z₀ z₁ Φ Ψ Λ : M.Domain}
variable (base : BooleanZF.Cba_d pairs K L z₀) (part : PositivePart_d M K L z₀ B R)
    (src : Regular_d M B R A T z) (pr : Projection_d pairs C S B R f)
    (reg : Regular_d M C S D V z)

variable (M : Structure.{u}) in
set_predicate PrincipalPart_d / principalPart_m (B L p X) in M :=
  ⟪∀ q, q ∈ X ↔ q ∈ B ∧ entry_sat_l(q,p,L)⟫

include base part
theoremₛ principal_part (hp : M.mem p K) (cut : PrincipalPart_d M B L p X) :
    Ropen_d B R B X := by
  have mem q (hb : M.mem q B) := ((part.1 q).mp hb).1
  refine ⟨fun q h => ⟨((cut q).mp h).1,proper Z ((cut q).mp h).1⟩,?_,?_⟩
  · intro q r hq rq qx
    exact (cut _).mpr ⟨rq.1,base.order.trans r q p (mem r rq.1) (mem q hq) hp
      (((part.2 _ _).mp rq.2.2).2.2) ((cut q).mp qx).2⟩
  intro q hq _ dense
  refine (cut q).mpr ⟨hq,?_⟩
  obtain_dep ⟨u,neg⟩ := base.imp p z₀ hp base.bot_mem
  obtain_dep ⟨m,meet⟩ := base.meet q u (mem _ hq) neg.1
  apply (base.toBoolean_d.neg_test_l pairs (mem q hq) hp neg meet).mpr
  apply Classical.byContradiction
  intro ne
  have hb := (part.1 _).mpr ⟨meet.1,ne⟩
  obtain ⟨mq,mu⟩ := BooleanZF.meet_bounds_d pairs base.order meet
  obtain_dep ⟨v,vm,vx⟩ := dense m ⟨hb,proper Z hb,(part.2 _ _).mpr ⟨hb,hq,mq⟩⟩
  obtain ⟨vk,nv⟩ := (part.1 _).mp vm.1
  exact nv (base.toBoolean_d.disjoint_l pairs hp vk neg ((cut v).mp vx).2
    (base.order.trans _ _ _ vk meet.1 neg.1 ((part.2 _ _).mp vm.2.2).2.2 mu))

theoremₛ represented_part (op : Ropen_d B R B X) :
    ∃ p, M.mem p K ∧ PrincipalPart_d M B L p X := by
  have sub : M.MemberSubset X K := fun x hx => ((part.1 x).mp (op.1 _ hx).1).1
  obtain_dep ⟨p,sup⟩ := base.sup X sub
  refine ⟨p,sup.1,fun q => ⟨fun h => ⟨(op.1 q h).1,sup.2.1 q h⟩,?_⟩⟩
  rintro ⟨hq,qp⟩
  apply op.2.2 q hq (proper Z hq)
  intro v vq
  obtain ⟨vk,nv⟩ := (part.1 _).mp vq.1
  have vp := base.order.trans _ _ _ vk ((part.1 _).mp hq).1 sup.1
    ((part.2 _ _).mp vq.2.2).2.2 qp
  obtain_dep ⟨y,yx,t,ht,nt,tv,ty⟩ := below_sup Z base sub sup vk nv vp
  have tb := (part.1 _).mpr ⟨ht,nt⟩
  have yb := (op.1 y yx).1
  exact ⟨t,⟨tb,proper Z tb,(part.2 _ _).mpr ⟨tb,vq.1,tv⟩⟩,op.2.1 y t yb
    ⟨tb,proper Z tb,(part.2 _ _).mpr ⟨tb,yb,ty⟩⟩ yx⟩

theoremₛ principal_order (hp : M.mem p K) (hq : M.mem q K)
    (px : PrincipalPart_d M B L p X) (qy : PrincipalPart_d M B L q Y) :
    ent p q L ↔ M.MemberSubset X Y := by
  constructor
  · intro pq x hx
    obtain ⟨xb,xp⟩ := (px x).mp hx
    exact (qy x).mpr ⟨xb,base.order.trans _ _ _ ((part.1 x).mp xb).1 hp hq xp pq⟩
  intro sub
  by_cases zero : p = z₀
  · exact zero.symm ▸ base.bot_le q hq
  exact ((qy p).mp (sub _ ((px _).mpr ⟨(part.1 _).mpr ⟨hp,zero⟩,base.order.refl p hp⟩))).2

include src in
theoremₛ identify_part :
    ∃ Ψ, M.IsSetBijectionFromTo pairs Ψ K A ∧
      (∀ p X, ent p X Ψ ↔ M.mem p K ∧ PrincipalPart_d M B L p X) ∧
      ∀ p q X Y, ent p X Ψ → ent q Y Ψ → (ent p q L ↔ ent X Y T) := by
  obtainₛ Ψ,ff,read := ⟪p ∈ K ↦ X ∈ A | principalPart_sat_l(B,L,p,X)⟫ using pairs
  case total =>
    intro p _
    obtainₛ X,cut := ⟪q ∈ B | entry_sat_l(q,p,L)⟫
    exact ⟨X,cut⟩
  case unique =>
    exact fun _ _ X Y px py => Z.1.eq_of_same_members _ _ fun t => (px t).trans (py t).symm
  case bound => exact fun _ _ hp cut => (src.1 _).mpr (principal_part Z base part hp cut)
  have order p q X Y (px : ent p X Ψ) (qy : ent q Y Ψ) : ent p q L ↔ ent X Y T := by
    obtain ⟨hp,cx⟩ := (read _ _).mp px
    obtain ⟨hq,cy⟩ := (read _ _).mp qy
    rw [principal_order Z base part hp hq cx cy,src.2.2 X Y,
      and_iff_right (ff.output_mem_of_pairMember px),and_iff_right (ff.output_mem_of_pairMember qy)]
    all_goals rfl
  refine ⟨Ψ,⟨⟨ff,?_⟩,?_⟩,read,order⟩
  · intro p q X px qx
    have le := (src.2.2 _ _).mpr ⟨ff.output_mem_of_pairMember px,ff.output_mem_of_pairMember px,
      fun _ h => h⟩
    exact base.order.antisymm p q (ff.input_mem_of_pairMember px) (ff.input_mem_of_pairMember qx)
      ((order _ _ _ _ px qx).mpr le) ((order _ _ _ _ qx px).mpr le)
  intro X hx
  obtain_dep ⟨p,hp,cut⟩ := represented_part Z base part ((src.1 X).mp hx)
  exact ⟨p,hp,(read _ _).mpr ⟨hp,cut⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
