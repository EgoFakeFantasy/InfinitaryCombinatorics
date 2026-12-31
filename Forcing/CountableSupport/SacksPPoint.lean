import SacksDecisions
import MillerAllBases
import CheckedLaw
import BinaryProper

/-! P-point preservation for Sacks iterations of arbitrary internal length. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Sacks
open BinaryTree RowQuotient YesMetaZFC.SetTheory.Descriptive
variable {w A T B S p q r x y t s v u n a b i k m f g H D E J X Y L j z P F Q C W K V R G U : M.Domain}
local_alias "poset" => BinaryTree.Order pairs w B S A T false

noncomputable def pointTest : BinarySchema 0 :=
  ⟨closedₛ pBase_m (.bound 1) .newest⟩

noncomputable def keepsPoints := CheckedLaw.atStages formula pointTest true

/-- The countable-cofinality argument is the same all-generics
argument as for Miller. Only the adjacent factor uses Sacks trees. -/
theoremₛ point_rows : CheckedLaw.CountableGrounds.{u} formula true
    (fun _ z => PBase_d (pairing z)) := by
  intro G z enum onto w X b δ F K i D V U hw base it hd hv gen
  obtain ⟨rule,pr⟩ := rules z hw (Definable.factor z formula presentation.projections
    (Definable.nilEnv w))
  refine Miller.pbase_all_for z enum onto hw base rule pr it ?_ hd hv gen
  intro a j C S B R succ hc hs hb hr Y g
  refine Miller.checked_factor z ordered (fun _ c => PBase_d (pairing c))
    (pBase_m (.bound 1) .newest)
    (fun _ c η => pBase_sat_l (pairing c) c.1 η (.bound 1) .newest)
    ?_ hw it succ hc hs hb hr g
  intro N c η sat v W L nat generic fam
  obtain_dep ⟨a,ha,pos⟩ := (TreeFactor.formula_iff c test η).mp sat
  obtain_dep ⟨B,tree⟩ := sacks_order c pos
  have eq := Structure.IsOmega.eq_l c.1 ha nat
  subst a
  obtain ⟨pre,top⟩ := ordered.valid N c η sat
  have O : Cond_order_d N (η.bound 1) (η.bound 2) (η.bound 1) :=
    ⟨pre.1,pre.2,fun p _ h => (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l c)) _
      ((tree.edge p _).mp h).2.1).elim⟩
  obtain_dep ⟨p,gp⟩ := generic.inhabited
  have gt := generic.upward p _ gp top.1 (top.2 p (generic.proper p gp).1)
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l O (ZFC.models_zf_l c) generic gt
  have ez := preserves_zfc_l O c generic
  exact ⟨O,ez,e,chk,preserve_pbase c nat tree O generic gt ez e chk full inj fam⟩

theoremₛ derives_pbase_iteration : Derives ZFC keepsPoints :=
  CheckedLaw.derives_support formula pointTest true (fun _ z => PBase_d (pairing z))
    (fun _ c η => pBase_sat_l (pairing c) c.1 η (.bound 1) .newest) point_rows

theoremₛ preserves_pbase {δ b : M.Domain} {U : M.Domain → Prop}
    (hw : M.IsOmega w) (base : PBase_d pairs w X)
    (it : Row_iteration_d pairs true w b (successor (Definable.nameSchema formula))
      (Definable.nilEnv w) δ F K)
    (hd : Entry_d M i D F) (hv : Entry_d M i V K) (gen : Generic_d M D V D U) :
    Miller.CheckedAt Z (fun _ z => PBase_d (pairing z)) w X b D V U :=
  CheckedLaw.preserves_support Z formula pointTest true (fun _ z => PBase_d (pairing z))
    (fun _ c η => pBase_sat_l (pairing c) c.1 η (.bound 1) .newest)
    derives_pbase_iteration hw base it hd hv gen

end Sacks
end InfinitaryCombinatorics.CountableSupport
