import Formalizations.UniversalNull.DecideTraceLevel
import Formalizations.UniversalNull.ForestFixed
import Formalizations.UniversalNull.ForestCompression

/-! A single raw condition and one prefix depth suffice for every local compression request over the same event. -/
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
open Forest RandomInput Insertion
variable (ord : Cond_order_d M v L v) (hd : M.mem d v)
    (top : ∀ p, M.mem p v → ent p d L)
local_alias "At" => extension_l M zf v L v
local_alias "ip" => fun {N : Structure.{u}} (z' : N.Models ZFC) =>
  kpair_interpretation_l N z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z')))
open Prefix
variable (names : ForestNames_d M w s G R b v L d A T t)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (prodX : M.IsCartesianProduct pairs X w P)
    {f₁ f₂ f₃ h₁ h₂ h₃ H₁ H₂ H₃ : M.Domain}
    (id : ∀ p q, ent p q g ↔ M.mem p v ∧ q = p)
    (pool : Name_pool_d M v A t U) (step : Two_step_d M v L v d A T U C K)
    (dst : Cond_order_d M C K C) (reg : Forest.Regular_d M C K Y O z)
variable {Γ J₀ G' Z₀ : M.Domain}
    (fam : Family_d pairs w P X F)
    (action : MountedAction_d pairs w P X F v L d A T C Y O g G' Γ Z₀)
    (pos : PositivePart_d M Y O z e J)

include ord hd top names onto step in
theoremₛ forest_stationary (hx : M.mem x C) (xp : KPair_d M x p r)
    (dec : LevelAt Z w P b v L d r p n)
    (one : ForestMotion_d M w P v L d A T f H)
    (near : ∀ k x l y, Prefix.Point_d M f k x l y → k = l ∧ Agree_d M n x y) :
    Rel_force_d M v L v H p r r := by
  obtain ⟨hr,hp,pr⟩ := (two_step_mem_l step xp).mp hx
  have nr : Name_d M v r := ⟨U,hr,step.closed⟩
  apply forced_relation Z enum onto ord hp.1 one.1 nr nr
  intro Ω bg gp a c h va vc vh
  obtain rfl := qval_unique_l va vc
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l ord zf bg (bg.upward _ _ gp hd (top p hp.1))
  have ez := preserves_zfc_l ord Z bg
  obtain_dep ⟨B',vb⟩ := name_value_l (R := L) (z := v) (U := Ω) names.1
  obtain_dep ⟨R',vr⟩ := name_value_l (R := L) (z := v) (U := Ω) names.2.1
  have motion := forest_motion_value Z ord one bg e chk vb vr vh
  have ha := (qval_mem_forcing_l ord zf bg va vb).mp ⟨p,gp,pr⟩
  have height := dec Ω bg gp e chk _ va
  refine (motion.2 _ _).mpr ⟨ha,ha,?_⟩
  intro k hk x hx l hl y hy xy u
  obtain_dep ⟨i,t,j,a',edge,rfl,rfl,rfl,rfl⟩ := pull_piece_point Z ez e inj full xy
  obtain ⟨rfl,ag⟩ := near _ _ _ _ edge
  have agree := (old_agree e inj full).mpr ag
  exact ⟨height.2 _ hk _ hx _ hy agree u,height.2 _ hk _ hy _ hx (flip agree) u⟩

include hw py ord hd top names onto prodX step dst reg fam action pos in
theoremₛ mounted_run (hq : M.mem q e) :
    ∃ r, M.mem r e ∧ ∃ n, M.mem n w ∧ UniformRun_d pairs w P Y O F G' Γ q r n := by
  obtain ⟨qa,nq⟩ := (pos.1 _).mp hq
  obtain_dep ⟨x,xq⟩ := nonempty_open Z reg nq
  have op := (reg.1 _).mp qa
  obtain_dep ⟨y,p,r,n,yx,yp,hn,dec⟩ :=
    decide_trace_level Z hw py ord hd top names enum onto step dst (op.1 _ xq).1
  have yq := op.2.1 _ _ (op.1 _ xq).1 yx xq
  obtain_dep ⟨W,wo,yw,low⟩ := ropen_condition_l zf dst yx.1 yx.2.1
  have wa := (reg.1 _).mpr wo
  refine ⟨W,(pos.1 _).mpr ⟨wa,fun eq => reg.2.1 y (eq ▸ yw)⟩,n,hn,?_⟩
  obtain ⟨ident,rep,_,_,_,read⟩ := action
  apply run_of_stable Z hw py prodX fam rep.1
  intro f h fh near
  obtain_dep ⟨_,H,one,diag⟩ := ((read _ _).mp fh).2
  have rr := forest_stationary Z ord hd top names enum onto step yx.1 yp dec one near
  obtain ⟨hr,hp,_⟩ := (two_step_mem_l step yp).mp yx.1
  have nr : Name_d M v r := ⟨U,hr,step.closed⟩
  have yy : RandomInput.Match_d M v L C g H y y :=
    ⟨yx.1,yx.1,p,r,p,r,r,yp,yp,(ident _ _).mpr ⟨hp.1,rfl⟩,nmap_identity_l zf ident nr,rr⟩
  obtain_dep ⟨U',hu,qu⟩ := diag.1.1.1.2.2 q qa
  have yu := (((diag.2.2 _ _).mp qu).2.2 y y yy).mpr yq
  exact ⟨U',hu,qu,(reg.2.2 _ _).mpr ⟨wa,hu,low U' ((reg.1 U').mp hu) yu⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
