import BlockRowBound
import BoundRows
import BlockPreservation

/-! Finite support direct limits and countable exceptions at cofinality ω. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BlockSplitting
variable {w X N b B R D V J F K H G L i y x n j a f g z h k m c Y S P A δ γ α : M.Domain}

variable {U : M.Domain → Prop}
local_alias "cut" => fun p => M.mem p B ∧ U p
local_alias "early" => extension_l M zf B R B (fun p => M.mem p B ∧ U p)
local_alias "later" => extension_l M zf D V D U
local_alias "atRow" => Miller.CheckedAt Z Property w X b

/-- If every prefix only sees countable subsets of Y, then Y is
countable at the limit. Use a single membership table and a countable
cofinal set of rows. No chain condition is needed. -/
theoremₛ countable_by_rows (hw : M.IsOmega w) (sys : Row_system_d pairs δ F K b)
    (support : Row_system_supp_d pairs false w F) (cf : M.IsCofinality pairs w γ)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    (all : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    {Y : (later).Domain} (subY : (later).MemberSubset Y (e X))
    (prev : ∀ α, M.mem α γ → ∀ B R, Entry_d M α B F → Entry_d M α R K →
      SmallTrace Z w X b B R D V U e Y) : (later).CardinalLessOrEqual (pairing ez) Y (e w) := by
  have st := sys.stages γ D V hd hv
  have nat := image_omega_kp_l e inj all zf (ZF.modelsKP (ZFC.models_zf_l ez)) hw
  obtain_dep ⟨τ,name⟩ := gname_exists_l zf st.base
  obtain_dep ⟨T,gv⟩ := name_value_l (R := V) (z := D) (U := U) name.1
  have filter := gname_value_l zf st.order gen name gv e chk
  -- Index the union by the condition sets of the selected rows.
  obtain_dep ⟨L,size,sub,sup⟩ := cofinal_range Z cf
  obtainₛ J,rest := ⟪F ↾ L⟫ using pairs
  have atγ := (sys.conditions.2.2 γ).mpr ⟨D,hd⟩
  have dom := rest.isDomainOf sys.conditions.2.2
    (fun i hi => sys.conditions.1.transitive γ atγ i (sub i hi))
  have funJ := rest.isSetFunction sys.conditions.2.1
  obtainₛ A,ran := ⟪ranₛ(J)⟫
  obtain_dep ⟨l,fl⟩ := small_range Z (hw.isOrdinal kp) size
    funJ dom ran
  obtain_dep ⟨H,table⟩ := Miller.read_table Z st.order gen st.base e chk X Y
  refine parts ez nat (A := e A) (H := e H) (G := T) ⟨e l,image_injection_l e inj all fl⟩ subY ?_ ?_
  · intro B' hB S trace
    obtain ⟨B,hb,rfl⟩ := (all A B').mp hB
    obtain_dep ⟨α,aj⟩ := (ran B).mp hb
    obtain ⟨ha,ab⟩ := (rest.2 α B).mp aj
    have lt := sub α ha
    obtain_dep ⟨_,R,_,ar⟩ := prefix_rows Z sys hd lt
    have row := sys.stages α B R ab ar
    have link := sys.links α γ B R D V ab ar hd hv ((sys.conditions.1.mem atγ).transitive.memberSubset lt)
    obtain_dep ⟨j,h⟩ := prefix_model Z row.order st.order link gen
    exact row_bound Z row h ez e chk all inj filter (prev α lt B R ab ar) table trace
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (all X y).mp (subY y hy)
  obtain_dep ⟨q,gq,xq⟩ := (table x hx).mp hy
  obtain_dep ⟨α,ha,B,ab,qb⟩ := WeakBounding.in_row Z sys support cf sub sup hd hv (gen.proper q gq).1
  exact ⟨e B,(image_member_l e inj all).mpr ((ran B).mpr ⟨α,(rest.2 α B).mpr ⟨ha,ab⟩⟩),
    (seen_iff Z ez e inj all filter).mpr ⟨q,gq,qb,xq⟩⟩

/-- At cofinality ω the endpoint function need not occur in a prefix.
Reflect just the uniform interval tests to the traces. -/
theoremₛ low (hw : M.IsOmega w) (sys : Row_system_d pairs δ F K b)
    (support : Row_system_supp_d pairs false w F) (cf : M.IsCofinality pairs w γ)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (prev : Miller.Before Z Property w X b F K U γ) : atRow D V U := by
  have st := sys.stages γ D V hd hv
  obtain_dep ⟨p,hp⟩ := gen.inhabited
  have gb := gen.upward p b hp st.base (st.top p (gen.proper p hp).1)
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l st.order zf gen gb
  have ez := preserves_zfc_l st.order Z gen
  refine ⟨ez,e,chk,?_⟩
  intro c hc Y subY bad
  apply countable_by_rows Z hw sys support cf hd hv gen ez e chk all inj subY
  intro α ha B R hb hr j h i ci comm Q sub inc
  have old := (checked_iff Z (sys.stages α B R hb hr).base h.zfc i ci).mp (prev α ha B R hb hr)
  rw [← comm w] at hc bad
  obtain ⟨d,hd',rfl⟩ := (h.full (i w) c).mp hc
  exact old d hd' Q sub (reflect_test j h.injective h.full bad inc)

end BlockSplitting

end InfinitaryCombinatorics.CountableSupport
