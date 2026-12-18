import LaverSplitRows
import ClassicalIteration

/-! The one-step ω-splitting theorem in the original derivation kernel. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Laver
open YesMetaZFC.SetTheory.Descriptive Miller
variable {ω S A T B R p q r t s v u x D : M.Domain}
local_alias "order" => TreeFactor.TreeOrder_d (M := M) test ω A T S
local_alias "aux" => Miller.Poset_d pairs ω B R S
variable {X Y F J Q K L C W H E c a b i j k n l d f g h z y o P w : M.Domain}

variable {N U G : M.Domain}

variable (L : BinarySchema 1) in
variable (M : Structure.{u}) in
set_predicate TreeSplit_d / treeSplit_m () bound in M using L :=
  ⟪∀ ω W D V b w x, Formula.satisfies_isOmega_iff(ω) → omegaSplit_sat_l(ω,W) →
    TreeFactor.treeOrder_sat_l(ω,D,V,b) → check_sat_l(b,ω,w) → check_sat_l(b,W,x) →
    force_all_anchor_sat_l[⟨omegaSplit_m (.bound 1) .newest, omegaSplit_m_freeClosed _ _ rfl rfl⟩]
      (rowₛ[x,w],D,V,D)⟫

noncomputable def singleSplit : Sentence :=
  ⟨treeSplit_m test,treeSplit_m_freeClosed test⟩

/-- One step preserves each given ω-splitting family. No CH is used. -/
theoremₛ derives_omega_split : Derives ZFC singleSplit := by
  apply Values.derive_on_countable_grounds
  intro N C enum onto η
  apply (treeSplit_sat_l test N C.1 η).mpr
  intro ω W D V b w x hw cof order cw cx p hp nz
  let ρ := (((Definable.nilEnv ω).push V).push D).push b
  have sat := (TreeFactor.formula_iff C test ρ).mpr ⟨ω,hw,order⟩
  obtain ⟨pre,base⟩ := ordered.valid N C ρ sat
  have O : Cond_order_d N D V D := ⟨pre.1,pre.2,fun a _ h =>
    (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l C)) D ((order.2.2.2 a D).mp h).2.1).elim⟩
  have z := ZFC.models_zf_l C
  have nw := check_name_l N (check_range_l N z) base.1 cw
  have nx := check_name_l N (check_range_l N z) base.1 cx
  apply forces_countable_l O z enum onto (omegaSplit_m (.bound 1) .newest)
    (omegaSplit_m_freeClosed _ _ rfl rfl)
    (⟨Surface.sp_cons x (Surface.sp_cons w Fin.elim0),fun _ => D⟩ : Env N 2)
    (Fin.cases nx (Fin.cases nw (fun i => Fin.elim0 i))) hp nz
  intro G gen gp ξ val
  have gb := gen.upward p b gp base.1 (base.2 p hp)
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l O z gen gb
  have ez := preserves_zfc_l O C gen
  have ew : ξ.bound 1 = e ω := qval_unique_l (val 1) (chk ω w cw)
  have ex : ξ.bound 0 = e W := qval_unique_l (val 0) (chk W x cx)
  apply (omegaSplit_sat_l _ ez.1 ξ (.bound 1) .newest).mpr
  change OmegaSplit_d _ (ξ.bound 1) (ξ.bound 0)
  rw [ew,ex]
  exact preserve_omega_split C hw order gen ez e chk all inj cof

end Laver
end InfinitaryCombinatorics.CountableSupport
