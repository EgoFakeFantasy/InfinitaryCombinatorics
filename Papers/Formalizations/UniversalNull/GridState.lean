import Formalizations.UniversalNull.CheckedGrid
import Formalizations.UniversalNull.QuotientTransfer

/-! Evaluate the quotient of the checked relative product by its
second coordinate. The completion includes all new regular opens. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
variable {A B C E H J K Y U G S z F L W O : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
variable {I Q u v : M.Domain}

variable {N : Structure.{u}} (L₀ : N.Models ZFC) (e : M.Domain → N.Domain)
  (inj : Function.Injective e) (full : ∀ q v, N.mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
local_alias "target" => kpair_interpretation_l N (And.left L₀)
  (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l L₀)))
local_alias "edge" => image_entry_iff_l e inj full (KP.exists_pair kp) L₀.1
local_alias "member" => image_member_l e inj full
include Z L₀ inj full

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate GridState_d / gridState_m (w C H G) in M using K₀ :=
  ⟪∃ X A R z f, (∀ c, c ∈ X ↔ c ∈ C ∧ ∃ a, ∃ b ∈ G, kpair_sat_l(c,a,b)) ∧
    cond_order_sat_l(X,H,C) ∧ (∃ c, c ∈ X) ∧
    recompleted_sat_l(X,H,C,A,R,z) ∧ probability_sat_l(w,A,R,z,f)⟫
end

variable {Ω : M.Domain → Prop} {Γ : N.Domain}
  (read : ∀ v, N.mem v Γ ↔ ∃ x, Ω x ∧ e x = v)
include read

theoremₛ checked_filter (gen : Generic_d M E J E Ω) : FactorFilter_d N (e E) (e J) Γ := by
  obtain_dep ⟨d,gd⟩ := gen.inhabited
  refine ⟨?_,⟨e d,(read _).mpr ⟨d,gd,rfl⟩⟩,?_,?_⟩
  · intro x gx
    obtain_dep ⟨a,ga,rfl⟩ := (read x).mp gx
    exact (member).mpr (gen.proper a ga).1
  · intro x gx y hy xy
    obtain_dep ⟨a,ga,rfl⟩ := (read x).mp gx
    obtain_dep ⟨b,hb,rfl⟩ := (full E y).mp hy
    exact (read _).mpr ⟨b,gen.upward a b ga hb ((edge a b J).mpr xy),rfl⟩
  intro x gx y gy
  obtain_dep ⟨a,ga,rfl⟩ := (read x).mp gx
  obtain_dep ⟨b,gb,rfl⟩ := (read y).mp gy
  obtain_dep ⟨c,gc,ca,cb⟩ := gen.directed a b ga gb
  exact ⟨e c,(read _).mpr ⟨c,gc,rfl⟩,(edge c a J).mp ca,(edge c b J).mp cb⟩

theoremₛ checked_grid_state (hw : M.IsOmega w)
    (left : BooleanZF.Cba_d pairs A R z) (right : BooleanZF.Cba_d pairs B S z)
    (zu : M.mem z U) (ua : M.MemberSubset U A) (ub : M.MemberSubset U B)
    (pos : PositivePart_d M A R z D V) (pos' : PositivePart_d M B S z E J)
    (base : PositivePart_d M U S z I T)
    (od : Cond_order_d M D V D) (oe : Cond_order_d M E J E) (oi : Cond_order_d M I T I)
    (proj : Projection_d pairs D V I T p) (proj' : Projection_d pairs E J I T q)
    (lp : ∀ a i, ent a i p ↔ M.mem a D ∧ Ceiling_d M R U a i)
    (rp : ∀ a i, ent a i q ↔ M.mem a E ∧ Ceiling_d M S U a i)
    (grid : Grid_d M D V E J p q C H) (gen : Generic_d M E J E Ω)
    (sample : SampledQuotient_d target (e w) (e A) (e R) (e z) (e U) Γ) :
    GridState_d target (e w) (e C) (e H) Γ := by
  have hn := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l L₀)) hw
  have result := quotient_transfer_in_model L₀ (e w) (e A) (e R) (e B) (e S) (e z) (e U) Γ hn
    (checked_algebra Z L₀ e inj full left) (checked_algebra Z L₀ e inj full right)
    ((member).mpr zu) ((image_subset_iff_l e inj full).mpr ua) ((image_subset_iff_l e inj full).mpr ub)
    sample (e D) (e V) (e E) (e J) (e I) (e T) (e p) (e q) (e C) (e H)
    (check_part Z L₀ e inj full pos) (check_part Z L₀ e inj full pos')
    (check_part Z L₀ e inj full base) (image_cond_order_l kp L₀.1 e inj full od)
    (image_cond_order_l kp L₀.1 e inj full oe) (image_cond_order_l kp L₀.1 e inj full oi)
    (check_projection Z L₀ e inj full proj) (check_projection Z L₀ e inj full proj')
    (check_ceiling Z L₀ e inj full lp) (check_ceiling Z L₀ e inj full rp)
    (check_grid Z L₀ e inj full grid) (checked_filter Z L₀ e inj full read gen)
  obtain_dep ⟨X,_,_,_,_,_,_,_,parts,ox,_,_,_,_,_,K,W,t,_,f,reg,_,_,_,prob,_⟩ := result
  obtain_dep ⟨b,gb⟩ := gen.inhabited
  obtain_dep ⟨i,hi,bi⟩ := proj'.1.2.2 b (gen.proper b gb).1
  obtain_dep ⟨a,ha,ai⟩ := proj.2.1 i hi
  obtain_dep ⟨c,pair⟩ := (pairs).total a b
  have hc := (grid.1 c).mpr ⟨a,ha,b,(gen.proper b gb).1,pair,i,ai,bi⟩
  exact ⟨X,K,W,t,f,parts.1,ox,⟨e c,(parts.1 _).mpr ⟨(member).mpr hc,e a,e b,
    (read _).mpr ⟨b,gb,rfl⟩,image_kpair_l e full pair⟩⟩,reg,prob⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
