import ChartValue
import MillerTraceData

/-! Choosing the projected charts in a hull uniformly over all successor rows. -/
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

variable (M : Structure.{u}) in
private set_predicate ChartAt_d / chartAt_m (ω b F f x h) in M :=
  ⟪∃ β H α y z A t C B D, kpair_sat_l(x,β,H) ∧ Formula.satisfies_isSuccessor_iff(β,α) ∧
    entry_sat_l(β,y,f) ∧ kpair_sat_l(y,A,z) ∧ kpair_sat_l(z,t,C) ∧
    entry_sat_l(α,B,F) ∧ entry_sat_l(β,D,F) ∧ chartName_sat_l(ω,α,B,b,t,D,H,h)⟫

def HasCharts (M : Structure.{u}) (ω α B b t D P N : M.Domain) : Prop :=
  ∀ H, M.mem H P → M.mem H N → ∃ h, M.mem h N ∧ ChartName_d M ω α B b t D H h

/-- One partial function suffices for the whole iteration. Its key
contains the successor and the old table. The same presentation
function f is used here and in the master construction. -/
theoremₛ chart_selector (sys : Row_system_d pairs δ F T b) (fn : M.IsSetFunction pairs f)
    (ω P : M.Domain) :
    ∃ g, ∀ χ I N, Hsub_d pairs ω χ I N → M.mem g N →
      ∀ α B R β D V A t C y z, M.mem β N → M.SuccessorOf β α →
        Entry_d M α B F → Entry_d M α R T → Entry_d M β D F → Entry_d M β V T →
        Entry_d M β y f → KPair_d M y A z → KPair_d M z t C →
        ∀ J L S, Two_step_d M B R B b A J L C S → Row_repr_d M α t C S D V →
          HasCharts M ω α B b t D P N := by
  obtainₛ W,prod := ⟪δ × P⟫ using pairs
  let ρ := ((((Definable.nilEnv ω).push ω).push b).push F).push f
  let φ : BinarySchema 4 := {
    code := closedₛ chartAt_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel x h : φ.denote ρ x h ↔ ChartAt_d M ω b F f x h :=
    readₛ chartAt_sat_l M Z.1 ((ρ.push x).push h)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨g,gf,pick⟩ := select_partial Z φ ρ _ rel W
  refine ⟨g,?_⟩
  intro χ I N hull gn α B R β D V A t C y z bn succ hb hr hd _ by' key code J L S two repr H hp hn
  have bd := (sys.conditions.2.2 β).mpr ⟨D,hd⟩
  obtain_dep ⟨x,xh⟩ := (pairs).total β H
  obtain_dep ⟨h,chart⟩ := chart_name Z (sys.stages α B R hb hr) two repr ω H
  obtain_dep ⟨u,xu,β',H',α',y',z',_,t',_,B',D',xh',succ',by'',key',code',hb',hd',ok⟩ :=
    pick x ((prod x).mpr ⟨β,bd,H,hp,xh⟩) ⟨h,β,H,α,y,z,A,t,C,B,D,xh,succ,by',key,code,hb,hd,chart⟩
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M xh xh'
  have eq := Structure.SuccessorOf.predecessor_eq Z.1
    (sys.conditions.1.mem ((sys.conditions.2.2 α).mpr ⟨B,hb⟩)) succ succ'
  subst α'
  have eqy := fn.2 β y y' by' by''
  subst y'
  have eqz := (kpair_injective_l M key key').2
  subst z'
  have eqt := (kpair_injective_l M code code').1
  have eqb := sys.conditions.2.1.2 α B B' hb hb'
  have eqd := sys.conditions.2.1.2 β D D' hd hd'
  subst t' B' D'
  exact ⟨u,hull_lookup Z hull gf gn (hull_pair Z hull bn hn xh) xu,ok⟩

end RowQuotient
end InfinitaryCombinatorics.CountableSupport
