import TraceLabels
import TraceSchedule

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

variable {ω α B R b A T t L C S D V N W E f H m : M.Domain}

variable {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U

def Projects (Z : M.Models ZFC) (α t B R E : M.Domain) (U : M.Domain → Prop)
    (e : M.Domain → (later).Domain) (J : (later).Domain) : Prop :=
  ∀ i Y, Entry_d M i Y E → ∃ y, Entry_d later (e i) y J ∧
    (∀ v, Entry_d later (e i) v J → v = y) ∧
    ∀ v, (later).mem v y ↔ ∃ r a s, M.mem r Y ∧ U a ∧ Row_append_d M α t a s r ∧
      Qval_d M B R B U s v

theorem project_labels {X}
    (row : Row_stage_d M α B R b) (two : Two_step_d M B R B b A T L C S)
    (repr : Row_repr_d M α t C S D V)
    (seq : M.IsSetFunctionFromTo pairs E ω W)
    (req : ∀ i Y, Entry_d M i Y E → RequestIn_d M D V N Y)
    (fn : M.IsSetFunctionFromTo pairs f ω X)
    (tags : ∀ i h, Entry_d M i h f → Labels_d M α t B L E i h)
    (name : Nseq_d M B b f H) (gen : Generic_d M B R B U)
    (e : M.Domain → (later).Domain)
    (chk : ∀ x c, Check_d M b x c → Qval_d M B R B U c (e x))
    (inj : Function.Injective e) {J} (hj : Qval_d M B R B U H J) :
    Projects Z α t B R E U e J := by
  have val := (nseq_value_l row.order zf gen row.base name hj e chk).2
  intro i Y iy
  obtain_dep ⟨h, _, ih⟩ := fn.2.2 i (seq.input_mem_of_pairMember iy)
  obtain_dep ⟨nh, Y', iy', law⟩ := tags i h ih
  have eq := seq.1.2 i Y' Y iy' iy
  subst Y'
  obtain_dep ⟨y, hy⟩ := name_value_l (R := R) (z := B) (U := U) nh
  refine ⟨y, (val _ _).mpr ⟨i, h, ih, rfl, hy⟩, ?_, ?_⟩
  · intro v iv
    obtain_dep ⟨j, k, jk, eq', kv⟩ := (val _ _).mp iv
    have ji := inj eq'
    subst j
    have kh := fn.1.2 i k h jk ih
    subst k
    exact qval_unique_l kv hy
  intro v
  apply (qval_mem_l row.order zf gen hy).trans
  constructor
  · rintro ⟨s, a, sa, ga, sv⟩
    obtain_dep ⟨_, _, r, ry, app⟩ := (law s a).mp sa
    exact ⟨r, a, s, ry, ga, app, sv⟩
  rintro ⟨r, a, s, ry, ga, app, sv⟩
  have ab := (gen.proper a ga).1
  have sl := (row_repr_decode_l zf row two repr ((req i Y iy).2.1 r ry) ab app).1
  exact ⟨s, a, (law s a).mpr ⟨sl, ab, r, ry, app⟩, ga, sv⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
