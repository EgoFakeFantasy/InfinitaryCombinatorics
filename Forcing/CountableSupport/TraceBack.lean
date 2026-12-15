import TraceCommon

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
variable {χ I κ P : M.Domain}

variable {δ F G w v τ K u' c : M.Domain} {ρ : Env M 0}

/-- Read the fused tree below any stronger row. For each test we
may take a fresh generic through that row's prefix. The resulting
common refinement is a condition of the original iteration. -/
theorem trace_back (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (row : Row_stage_d M α B R b) (two : Two_step_d M B R B b A T L C S)
    (repr : Row_repr_d M α t C S D V) (O : Cond_order_d M D V D)
    (seq : M.IsSetFunctionFromTo pairs E ω W)
    (req : ∀ i Y, Entry_d M i Y E → RequestIn_d M D V N Y)
    (cover : ∀ Y, M.mem Y W → TraceDense_d M D V N Y →
      ∃ i Z', M.mem i ω ∧ Entry_d M i Z' E ∧ M.MemberSubset Z' Y)
    {X} (fn : M.IsSetFunctionFromTo pairs f ω X)
    (tags : ∀ i h, Entry_d M i h f → Labels_d M α t B L E i h)
    (name : Nseq_d M B b f H) (cw : Check_d M b ω c)
    (nt : Name_d M B T) (nu : Name_d M B u')
    {s q j} (jc : M.mem j C) (key : KPair_d M j m s) (app : Row_append_d M α t m s q)
    (force : Forces_d M B R B guideSchema.code.erase ((guideEnv T A c H u').push s) m) :
    TraceMaster_d M D V N W q := by
  refine ⟨(repr.conditions q).mpr ⟨j, jc, m, s, key, app⟩, ?_⟩
  intro Y yw dense r rq
  obtain_dep ⟨i, Z', hi, iz, inc⟩ := cover Y yw dense
  obtain_dep ⟨k, kc, a, z, ak, ar⟩ := (repr.conditions r).mp rq.1
  obtain_dep ⟨_, _, edge, ord⟩ := row_repr_map_l zf two row.rows repr
  have le := (ord k j r q ((edge k r).mpr ⟨kc, a, z, ak, ar⟩)
    ((edge j q).mpr ⟨jc, m, s, key, app⟩)).mp rq.2.2
  obtain ⟨am, rel⟩ := (two_step_le_l two kc jc ak key).mp le
  obtain_dep ⟨U, gen, ga⟩ := internal_generic_l row.order enum onto am.1 am.2.1
  have mem := (two_step_mem_l two key).mp jc
  have gm := gen.upward a m ga mem.2.1.1 am.2.2
  have gb := gen.upward m b gm row.base mem.2.1.2.2
  obtain_dep ⟨e, chk, full, inj⟩ := check_map_l row.order zf gen gb
  have value := fun {t} (ht : Name_d M B t) => name_value_l (R := R) (z := B) (U := U) ht
  obtain_dep ⟨Q, va⟩ := value (show Name_d M B A from ⟨L, two.root, two.closed⟩)
  obtain_dep ⟨J, vt⟩ := value nt
  obtain_dep ⟨x, vu⟩ := value nu
  obtain_dep ⟨y, vs⟩ := value (show Name_d M B s from ⟨L, mem.1, two.closed⟩)
  obtain_dep ⟨K, vh⟩ := value name.1
  have bound := guide_value Z row gen gm force va vt (chk ω c cw) vh vu vs
  obtain_dep ⟨Y', iy, _, vals⟩ := project_labels Z row two repr seq req fn tags name gen e chk inj vh i Z' iz
  have step := (two_step_mem_l two ak).mp kc
  obtain_dep ⟨w', vz⟩ := value (show Name_d M B z from ⟨L, step.1, two.closed⟩)
  have hq := (qval_mem_forcing_l row.order zf gen vz va).mp ⟨a, ga, step.2.2⟩
  have ez := preserves_zfc_l row.order Z gen
  obtain_dep ⟨v', vy, cmp⟩ := bound.2 (e i) ((full ω _).mpr ⟨i, hi, rfl⟩) Y' iy w'
    ⟨hq, fun eq => KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l ez)) Q (eq ▸ hq),
      (rel_force_truth_l row.order zf gen vz vs vt).mp ⟨a, ga, rel⟩⟩
  obtain_dep ⟨p, d, l, pz, gd, ap, vl⟩ := (vals v').mp vy
  have pd := (req i Z' iz).2.1 p pz
  exact ⟨p, pd, (req i Z' iz).1 p pz, inc p pz,
    trace_common Z row two repr O gen va vt rq.1 pd ar ap ga gd vz vl cmp⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
