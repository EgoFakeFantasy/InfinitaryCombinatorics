import FiniteCapture
import ClassicalIteration

/-! Single-step bounding in the object theory. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Bounding

variable {ω W D V b p q r s f g h i j x y n k H Y : M.Domain}

/-- The step hypothesis is checked afresh in the model of the prefix,
including the order on *its* set of conditions. -/
def Step (φ : UnarySchema 2) : Prop :=
  ∀ (N : Structure.{u}) (C : N.Models ZFC) (η : Env N 3), Formula.satisfies η φ.code.erase →
    Cond_order_d N (η.bound 1) (η.bound 2) (η.bound 1) ∧
      ∀ w X, N.IsOmega w → N.IsFunctionSpace (pairing C) X w w →
        Bounds N w X (η.bound 1) (η.bound 2)

variable (L : BinarySchema 1)

theoremₛ binary_step (top : TreeFactor.Full.{u} L) (pos : BinaryTree.Presents.{u} L) :
    Step.{u} (TreeFactor.formula L) := by
  intro N C η sat
  obtain_dep ⟨w,B,b,hw,order⟩ := pos N C η sat
  have pre := ((TreeFactor.ordered L top).valid N C η sat).1
  refine ⟨⟨pre.1,pre.2,?_⟩,?_⟩
  · intro p _ h
    exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l C)) _
      ((order.edge p _).mp h).2.1).elim
  intro a X ha space
  have eq := Structure.IsOmega.eq_l C.1 hw ha
  subst a
  exact bounds C hw (binary_capture C hw order) space

variable (I : kpair_convention_l.Interpretation M) in
set_predicate TreeForced_d / treeForced_m () bound in M using I, L :=
  ⟪∀ ω W D V b w x, Formula.satisfies_isOmega_iff(ω) → cofinal_sat_l(ω,W) →
    TreeFactor.treeOrder_sat_l(ω,D,V,b) → check_sat_l(b,ω,w) → check_sat_l(b,W,x) →
    force_all_anchor_sat_l[⟨cofinal_m (.bound 1) .newest, cofinal_m_freeClosed _ _ rfl rfl⟩]
      (rowₛ[x,w],D,V,D)⟫

noncomputable def treeForced : Sentence :=
  ⟨treeForced_m L,treeForced_m_freeClosed L⟩

/-- One step preserves each given pointwise cofinal family. No CH is used. -/
theoremₛ derives_tree (top : TreeFactor.Full.{0} L) (pos : BinaryTree.Presents.{0} L) :
    Derives ZFC (treeForced L) := by
  apply Values.derive_on_countable_grounds
  intro N C enum onto η
  apply (treeForced_sat_l L (pairing C) C.1 η).mpr
  intro ω W D V b w x hw cof order cw cx p hp nz
  let ρ := (((Definable.nilEnv ω).push V).push D).push b
  have sat := (TreeFactor.formula_iff C L ρ).mpr ⟨ω,hw,order⟩
  obtain ⟨O,step⟩ := binary_step L top pos N C ρ sat
  have base : Top_d (M := N) D V b := ((TreeFactor.ordered L top).valid N C ρ sat).2
  have z := ZFC.models_zf_l C
  have nw := check_name_l N (check_range_l N z) base.1 cw
  have nx := check_name_l N (check_range_l N z) base.1 cx
  apply forces_countable_l O z enum onto cofinalFormula closed
    (⟨Surface.sp_cons x (Surface.sp_cons w Fin.elim0),fun _ => D⟩ : Env N 2)
    (Fin.cases nx (Fin.cases nw (fun i => Fin.elim0 i))) hp nz
  intro G gen gp ξ val
  have gb := gen.upward p b gp base.1 (base.2 p hp)
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l O z gen gb
  have ez := preserves_zfc_l O C gen
  have ew : ξ.bound 1 = e ω := qval_unique_l (val 1) (chk ω w cw)
  have ex : ξ.bound 0 = e W := qval_unique_l (val 0) (chk W x cx)
  apply (read _ ez ξ).mpr
  rw [ew,ex]
  exact preserve C hw O gen gb ez e chk all inj cof (fun X => step ω X hw)

end Bounding

theoremₛ Sacks.derives_bounding : Derives ZFC (Bounding.treeForced Sacks.test) :=
  Bounding.derives_tree Sacks.test Sacks.full Sacks.presents

theoremₛ Silver.derives_bounding : Derives ZFC (Bounding.treeForced Silver.test) :=
  Bounding.derives_tree Silver.test Silver.full Silver.presents

end InfinitaryCombinatorics.CountableSupport
