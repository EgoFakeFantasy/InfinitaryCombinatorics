import Formalizations.UniversalNull.StageReal
import Formalizations.UniversalNull.StageValue
import Formalizations.UniversalNull.EventPoint

/-! In the completed extension, the transported label real is the value
of the injective chart at the payload of every point reading its clopens. -/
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
variable {H₁ H₀ : M.Domain}
    (high : ∀ p, M.mem p T → ent p b R)
    (table : LabelTable_d pairs w P T R D V d A K C H)
    (occ : Occurrences_d M T R C S H) (ff : fn F T B)
    (read : ∀ p U, ent p U F ↔ M.mem p T ∧ EventClosure_d M C S H p U)
    (rules : ForestRules_d (M := M) D V C S B I) (name : Birth.RuleName_d M C D B I r)
    (real : RealName_d M w T R b t) (map : Nmap_d M F t s)
    (bits : RowQuotient.Bits M w T R H₁ H₀)
    (split : Split_d M w T R H₁) (code : CodesName_d M w T R b t H₁)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate BooleanRead_d / booleanRead_m (G S w P H L t) bound in M using I₀ :=
  ⟪∃ Q, Formula.satisfies_isPowerSet_iff(Q,w) ∧ t ∈ Q ∧
    (∃ y, eventPoint_sat_l(G,w,L,y)) ∧
    (∀ y, eventPoint_sat_l(G,w,L,y) → ∃ k ∈ w, ∃ x ∈ Q, Prefix.unary_sat_l(w,k,x,y)) ∧
    ∀ k ∈ w, ∃ f, Formula.satisfies_isFunctionFromTo_iff(f,Q,Q) ∧ reads_sat_l(w,P,S,H,k,f) ∧
      RandomInput.uniform_sat_l(w,f) ∧ separates_sat_l(w,f) ∧ chart_sat_l(w,Q,Q,f) ∧
      ∀ y, eventPoint_sat_l(G,w,L,y) → ∀ x ∈ Q, Prefix.unary_sat_l(w,k,x,y) → entry_sat_l(x,t,f)⟫

include Z hw py src hb sys ord names step dst gen reg alg ev ce inj all
    high table occ ff read rules name real map bits split code in
theoremₛ boolean_read (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {G' S' t' : (E₃).Domain} (gs : ∀ v, (E₃).mem v G' ↔ ∃ Y, A₂ Y ∧ e Y = v)
    (vs : Qval_d M B O z A₂ r S') (vt : Qval_d M B O z A₂ s t') :
    BooleanRead_d (pairing (preserves_zfc_l (boolean_order Z alg) Z
      (generic_completion Z dst reg gen))) G' S' (e w) (e P) (e H₁) (e L) t' := by
  have big := boolean_order Z alg
  have g := generic_completion Z dst reg gen
  have ez := preserves_zfc_l big Z g
  have nat := (checked_law Z ez e inj all hw py).1
  have rm := occurrence_regular Z dst reg occ ff read
  have mt := occurrence_top Z dst occ ff read src hb high
  obtain_dep ⟨a,ga⟩ := gen.inhabited
  have gc : A₂ C := ⟨(reg.1 C).mpr (full_open Z C S),a,ga,(gen.proper a ga).1⟩
  have bound := stage_real Z src big rm mt g gc e ce real map vt
  have iso := completion_over Z dst gen reg alg e ce
  obtain_dep ⟨Q,py'⟩ := ZF.exists_powerSet (ZFC.models_zf_l ez) (e w)
  have point := fun y => point_iff Z dst gen ez e inj all reg ev gs (y := y)
  obtain_dep ⟨y,hy⟩ := actual_point Z ez e hw ord names step dst ev.1 gen enum onto iso (P := P)
  refine ⟨Q,py',(py' _).mpr bound,⟨y,(point y).mpr hy⟩,?_,?_⟩
  · intro u hu
    obtain ⟨su,hits⟩ := (point u).mp hu
    have ne := nonexceptional Z py src hb dst gen e inj all reg high alg table occ hits
    exact Prefix.decode_input ez nat py' ((py' u).mpr su) ne
  intro k' hk'
  obtain_dep ⟨k,hk,rfl⟩ := (all w k').mp hk'
  have base := first_generic Z ord names step dst gen
  have fgs := forest_filter Z dst gen reg alg e ce rules name vs
  obtain_dep ⟨f,fn',reads⟩ := make_reading ez py' (e P) S' (e H₁) (e k)
  have uf := reading_uniform Z ez e inj all base fgs hw py sys bits hk py' src hb fn' reads
  have sep := reading_separates Z ez e inj all base fgs hw py sys bits hk py' src hb fn' reads split
  refine ⟨f,fn',reads,uf,sep,separating_chart ez nat py' fn' uf sep,?_⟩
  intro u hu x hx xu
  have sync := sync_complete Z hw py src hb sys ord names step dst ez e inj all gen high reg alg
    table occ ff read hk xu ((point u).mp hu).2
  have val := mapped_sample Z src big rm mt g gc e ce inj all code real.1 map vt bound
    base fgs hw py sys bits hk py' hx sync
  obtain_dep ⟨v,_,xv⟩ := fn'.2.2 x hx
  have eq := ez.1.eq_of_same_members v t' (fun i => (reads x v xv i).trans (val i).symm)
  exact eq ▸ xv

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
