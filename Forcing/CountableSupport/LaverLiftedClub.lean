import ChartSelection
import HullWitness

/-! A uniform name for the splitting club of the Laver order in a prefix extension. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

open YesMetaZFC.SetTheory.Internal

variable {ω α β γ δ b B R C S D V A T P H K J Q L χ I N X Y W F E v w p q r s t
  a i j k n m f g h d u' y z : M.Domain}
variable {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U

variable (I : kpair_convention_l.Interpretation M) (L : BinarySchema 1) (hE : Extensional M) in
set_predicate TreeBase_d / treeBase_m (ω C) in M using I, L, hE :=
  ⟪∃ A T S, TreeFactor.treeOrder_sat_l(ω,A,T,S) ∧ Laver.splitBase_sat_l(ω,A,T,C)⟫

noncomputable def baseSchema : UnarySchema 2 := {
  code := closedₛ treeBase_m Laver.test (.bound 2) .newest }

theoremₛ base_law (ω C G : M.Domain) :
    baseSchema.denote (((Definable.nilEnv G).push ω).push G) C ↔ TreeBase_d pairs Laver.test ω C := by
  unfold baseSchema
  exact readₛ treeBase_sat_l pairs Laver.test Z.1 ((((Definable.nilEnv G).push ω).push G).push C)
    (.bound 2) .newest

theoremₛ identify_base (hw : M.IsOmega ω) (pos : TreeFactor.TreeOrder_d (M := M) Laver.test ω A T S)
    (club : TreeBase_d pairs Laver.test ω C) : Laver.SplitBase_d pairs ω A T C := by
  obtain_dep ⟨A',T',S',pos',good⟩ := club
  let env U V t := (((Definable.nilEnv ω).push V).push U).push t
  have same := (TreeFactor.description _ Laver.full).unique M Z (env A T S) (env A' T' S')
    ((TreeFactor.formula_iff Z _ _).mpr ⟨ω,hw,pos⟩) ((TreeFactor.formula_iff Z _ _).mpr ⟨ω,hw,pos'⟩)
  have eq : T = T' := same.1
  have eq' : A = A' := same.2.1
  subst A' T'
  exact good

/-- The club must belong to the particular hull N[G] provided by
the iteration theorem. Its name is chosen before taking the hull. -/
theoremₛ lifted_club (hull : Hsub_d pairs ω χ I N)
    (closed : PairClosed M K) (sel : Chooser Z baseSchema K b f) (fn : M.mem f N)
    (row : Row_stage_d M α B R b) (gen : Generic_d M B R B U)
    (bn : Inside M K N B) (rn : Inside M K N R) (wn : Inside M K N ω)
    (e : M.Domain → (later).Domain)
    (chk : ∀ x c, Check_d M b x c → Qval_d M B R B U c (e x))
    {Q J s : (later).Domain} (hw : (later).IsOmega (e ω))
    (pos : TreeFactor.TreeOrder_d (M := later) Laver.test (e ω) Q J s) :
    ∃ C, Ng_mem_d M B R B U N C ∧ Laver.SplitBase_d (pairing (preserves_zfc_l row.order Z gen)) (e ω) Q J C := by
  have ez := preserves_zfc_l row.order Z gen
  obtain_dep ⟨τ,name⟩ := gname_exists_l zf row.base
  obtain_dep ⟨G,vg⟩ := name_value_l (R := R) (z := B) (U := U) name.1
  have filter := gname_value_l zf row.order gen name vg e chk
  obtain_dep ⟨W,base⟩ := Laver.split_base ez hw pos
  obtain_dep ⟨C,cn,good⟩ := hull_witness Z hull closed sel fn row gen bn rn wn e chk filter _
    (fun Y => base_law ez (e ω) Y G) ⟨W,Q,J,s,pos,base⟩
  exact ⟨C,cn,identify_base ez hw pos good⟩

end RowQuotient
end InfinitaryCombinatorics.CountableSupport
