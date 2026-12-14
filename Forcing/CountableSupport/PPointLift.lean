import PPointReflection

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace PPoint

open YesMetaZFC.SetTheory.Internal

variable {ω D δ F K b χ H N w v i B R q : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U

/-- Evaluate the very same H(χ) lift certificate used by the proper
iteration lemma, at a generic containing the chosen master. -/
theorem lift_at (lift : Hlift_d M ω δ F K b χ H N w v)
    (hi : M.mem i δ) (hin : M.mem i N) (hb : Entry_d M i B F) (hr : Entry_d M i R K)
    (row : Row_stage_d M i B R b) (master : Mstr_d M B R B N q)
    (gen : Generic_d M B R B U) (gq : U q)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M B R B U s (e a)) :
    ∃ Y L : (later).Domain, Hsub_d (pairing ez) (e ω) (e χ) Y L ∧
      ∀ x, x ∈ L ↔ Ng_mem_d M B R B U N x := by
  obtain_dep ⟨ν, nh⟩ := ng_name_exists_l M zf B H
  obtain_dep ⟨μ, nn⟩ := ng_name_exists_l M zf B N
  obtain_dep ⟨Y, vy⟩ := name_value_l (R := R) (z := B) (U := U) nh.1
  obtain_dep ⟨L, vl⟩ := name_value_l (R := R) (z := B) (U := U) nn.1
  have forced := lift.2.2 i B R q ν μ hi hin hb hr row.order row.base master
    (row.top q master.1) nh nn
  let η : Env (later) 4 := hsub_env_l (e ω) (e χ) Y L
  have val : Env_val_d zf (hsub_env_l w v ν μ) η := by
    intro t
    cases t with
    | free => exact chk ω w lift.1
    | bound j => exact Fin.cases vl (Fin.cases vy
        (Fin.cases (chk χ v lift.2.1) (fun _ => chk ω w lift.1))) j
  have sat := (forcing_truth_l row.order zf gen hsub_body_m hsub_body_closed_l
    (hsub_env_l w v ν μ) η val).mp ⟨q, gq, forced⟩
  exact ⟨Y, L, (hsub_sat_l (pairing ez) ez.1 η (.bound 3) (.bound 2) (.bound 1) .newest).mp sat,
    ng_value_l row.order zf gen nn vl⟩

/-- The ground bound has already been chosen. Only the sequence in
N[G] varies. The reflected witness comes back to N by ground trace. -/
theorem master_diagonal {J t s X}
    (sys : Row_system_d pairs δ F K b) (hN : Hsub_d pairs ω χ H N)
    (lift : Hlift_d M ω δ F K b χ H N w v)
    (fn : M.mem F N) (kn : M.mem K N) (dn : M.mem D N) (jn : M.mem J N)
    (tn : M.mem t N) (sn : M.mem s N) (graph : Check_graph_d M b J)
    (dt : Entry_d M D t J) (cs : Check_d M b ω s)
    (lower : ∀ Y, M.mem Y N → M.mem Y D → TailSub_d M ω X Y) (xd : M.mem X D)
    (hin : M.mem i N) (hb : Entry_d M i B F) (hr : Entry_d M i R K)
    (master : Mstr_d M B R B N q) (gen : Generic_d M B R B U) (gq : U q)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M B R B U s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    (base : PBase_d (pairing ez) (e ω) (e D))
    {A : (later).Domain} (name : Ng_mem_d M B R B U N A)
    (seq : Levels (later) (e ω) (e D) A) :
    Diagonal_d (later) (e ω) (e D) A (e X) := by
  have row := sys.stages i B R hb hr
  have gb := gen.upward q b gq row.base (row.top q master.1)
  have hi := (sys.conditions.2.2 i).mpr ⟨B, hb⟩
  obtain_dep ⟨Y, L, ⟨nat, _, _, hy, _, _, _, _, _, model, sub, elem⟩, values⟩ :=
    lift_at Z lift hi hin hb hr row master gen gq ez e chk
  obtain_dep ⟨W, wl, diag⟩ := reflect_diagonal ez nat base seq
    (ZF.h_transitive_l (pairing ez) (ZFC.models_zf_l ez) hy) model.2 sub elem
    ((values _).mpr ⟨s, sn, chk ω s cs⟩) ((values _).mpr ⟨t, tn, chk D t ⟨J, graph, dt⟩⟩)
    ((values _).mpr name)
  obtain_dep ⟨hw, reg, lt, hh, _, _, _, _, _, m, a, el⟩ := hN
  have tr := ZF.h_transitive_l pairs zf hh
  have bn := selem_entry_value_l pairs m.2 tr zf hw a el fn hin sys.conditions.2.1.2 hb
  have rn := selem_entry_value_l pairs m.2 tr zf hw a el kn hin sys.relations.2.1.2 hr
  obtain_dep ⟨V, vn, vd, same⟩ := (ng_ground_trace_l Z hw reg lt hh m.2 a el row.order
    gen bn rn bn jn dn graph dt gb master gq e chk W).mp ⟨(values W).mp wl, diag.1⟩
  subst W
  have mem {x y} : e x ∈ e y ↔ M.mem x y := image_member_l e inj full
  apply diagonal_tail ez nat (base.1 _ (mem.mpr xd)) (mem.mpr xd) _ diag
  obtain_dep ⟨n, hn, tail⟩ := lower V vn vd
  refine ⟨e n, mem.mpr hn, fun z hz nz => ?_⟩
  obtain ⟨x, hx, rfl⟩ := (full X z).mp hz
  exact mem.mpr (tail x hx (mem.mp nz))

end PPoint

end InfinitaryCombinatorics.CountableSupport
