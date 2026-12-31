import Formalizations.UniversalNull.RandomClopens
import Formalizations.UniversalNull.OccurrenceName

/-! A name for the forest generic in the Boolean completion. It depends
only on the first-coordinate projection, not on any chosen label name. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Insertion
variable {C O N u v d α β γ : M.Domain}
local_alias "down" => Below_d M C S C
local_alias "cmp" => Cmp_d M C S C
local_alias "properC" => Insertion.proper Z
open RandomInput Guardrail.Prediction
variable {o ξ η θ r₀ r₁ a₀ a₁ : M.Domain}
local_alias "low" => Below_d M D V D
local_alias "full" => M.IsPowerSetOf
variable (hw : M.IsOmega w) (py : full P w)
    (src : Cond_order_d M T R T) (hb : M.mem b T)
    (sys : System_d pairs w P X T R b D V)
    (ord : Cond_order_d M D V D) (top : ∀ p, M.mem p D → ent p d V)
    (names : FactorNames_d M D V A J j) (pool : Name_pool_d M D A j W)
    (step : Two_step_d M D V D d A J W C S) (dst : Cond_order_d M C S C)
    (ck : Check_d M d w K)
variable {Ψ : M.Domain → Prop} (gen : Generic_d M C S C Ψ)
local_alias "first" => First_generic_d M D V Ψ
local_alias "E₁" => extension_l M zf D V D (First_generic_d M D V Ψ)
local_alias "E₂" => extension_l M zf C S C Ψ
local_alias "A₂" => fun Y => M.mem Y B ∧ ∃ x, Ψ x ∧ M.mem x Y
local_alias "E₃" => extension_l M zf B O z (fun Y => M.mem Y B ∧ ∃ x, Ψ x ∧ M.mem x Y)
variable (reg : Regular_d M C S B O z) (alg : BooleanZF.Cba_d pairs B O z)
    (ev : Evaluates_d M w P D V d A C B K L)
    (e : M.Domain → (E₃).Domain) (ce : ∀ a t, Check_d M C a t → Qval_d M B O z A₂ t (e a))
    (inj : Function.Injective e)
    (all : ∀ q v, (E₃).mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)

variable (l₀ : M.Models ZF) in
set_predicate ForestRules_d / forestRules_m (D V C S B I) in M using l₀ :=
  ⟪∀ p U, entry_sat_l(p,U,I) ↔ p ∈ D ∧ U ∈ B ∧ ∃ x ∈ C,
    rpr_sat_l(C,S,C,x,U) ∧ ∃ q s, kpair_sat_l(x,q,s) ∧ entry_sat_l(q,p,V)⟫

include Z reg in
theoremₛ forest_rules (D V : M.Domain) :
    ∃ I r, ForestRules_d (M := M) D V C S B I ∧ Name_d M B r ∧ Birth.RuleName_d M C D B I r := by
  obtainₛ A,un := ⟪D ∪ B⟫
  obtainₛ I,_rel,law := ⟪p,U ∈ A | p ∈ D ∧ U ∈ B ∧ ∃ x ∈ C,
    rpr_sat_l(C,S,C,x,U) ∧ ∃ q s, kpair_sat_l(x,q,s) ∧ entry_sat_l(q,p,V)⟫ using pairs
  obtain_dep ⟨r,nr,ru⟩ := Birth.name_rules Z ((reg.1 C).mpr (full_open Z C S)) D I
  exact ⟨I,r,fun p U => (law p U).trans ⟨fun h => h.2.2,
    fun h => ⟨(un p).mpr (.inl h.1),(un U).mpr (.inr h.2.1),h⟩⟩,nr,ru⟩

include Z dst gen reg alg ce in
theoremₛ forest_filter (rules : ForestRules_d (M := M) D V C S B I) (name : Birth.RuleName_d M C D B I r)
    {S' : (E₃).Domain} (val : Qval_d M B O z A₂ r S') :
    ∀ y, (E₃).mem y S' ↔ ∃ p, first p ∧ e p = y := by
  have g := generic_completion Z dst reg gen
  obtain_dep ⟨a,ga⟩ := gen.inhabited
  have gc : A₂ C := ⟨(reg.1 C).mpr (full_open Z C S),a,ga,(gen.proper a ga).1⟩
  have active := Birth.active_at Z (boolean_order Z alg) g gc e ce
    (fun p U h => ((rules p U).mp h).1) name val
  intro y
  rw [active y]
  constructor
  · rintro ⟨p,U,pu,gu,rfl⟩
    obtain_dep ⟨hp,_,x,hx,pr,q,s,xq,qp⟩ := (rules p U).mp pu
    have gx := (ropen_condition_hit_l zf dst hx (properC hx) pr.2.1 pr.2.2 gen).mp gu.2
    exact ⟨p,⟨hp,x,q,s,gx,xq,qp⟩,rfl⟩
  rintro ⟨p,⟨hp,x,q,s,gx,xq,qp⟩,rfl⟩
  have hx := (gen.proper x gx).1
  obtain_dep ⟨U,op,xu,min⟩ := ropen_condition_l zf dst hx (properC hx)
  have hu := (reg.1 U).mpr op
  exact ⟨p,U,(rules p U).mpr ⟨hp,hu,x,hx,⟨op,xu,min⟩,q,s,xq,qp⟩,⟨hu,x,gx,xu⟩,rfl⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
