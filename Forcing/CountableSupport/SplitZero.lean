import SplitInterval
import CheckedZero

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

variable {ω χ I N b B R X P : M.Domain}

theorem split_zero (zero : ∀ x, ¬ M.mem x b) (row : Row_stage_d M b B R b)
    (hull : Hsub_d pairs ω χ I N) (bn : M.mem B N) (rn : M.mem R N)
    (power : M.IsPowerSetOf P ω) (trace : Traced M N b P)
    (splits : ∀ Y, M.mem Y N → InfiniteReal_d M ω Y → Split_d M ω Y X)
    {m} (master : Mstr_d M B R B N m) : SplitMaster Z ω b B R N X m := by
  intro U gen gm
  have empty p (hp : M.mem p B) a (ha : M.mem a p) : False := by
    obtain_dep ⟨j, s, pair⟩ := (row.rows p hp).graph a ha
    exact zero j ((row.rows p hp).domain j s ⟨a, pair, ha⟩)
  have eq : U = (· = b) := by
    have gb := gen.upward m b gm row.base (row.top m master.1)
    funext q
    exact propext ⟨fun h => Z.1.eq_of_same_members q b fun a =>
      iff_of_false (empty q (gen.proper q h).1 a) (empty b row.base a), fun h => h.symm ▸ gb⟩
  subst U
  intro f cf Y yn big
  obtain_dep ⟨e, chk, full, inj⟩ := check_map_l row.order zf gen rfl
  have same : f = e := by
    funext a
    obtain_dep ⟨t, ct, _⟩ := zf_check_l M zf row.base a
    exact qval_unique_l (cf a t ct) (chk a t ct)
  subst f
  obtain ⟨y, rfl⟩ := trivial_check_onto_l row.order zf gen e chk full Y
  have real := (infinite_iff e inj full).mp big
  have mem := traced_mem Z hull row bn rn trace gen master gm e chk full inj ((power y).mpr real.1) yn
  exact (split_iff e inj full).mpr (splits y mem real)

/-- Apply the splitting interval property at zero to obtain the
first master below a specified member condition. -/
theorem first_split_master {α C S a}
    (zero : ∀ x, ¬ M.mem x b) (row : Row_stage_d M b B R b)
    (next : Row_stage_d M α C S b) (master : Mstr_d M B R B N b)
    (kept : SplitMaster Z ω b B R N X b)
    (interval : SplitInterval Z ω b B R b C S N X)
    (ha : M.mem a C) (an : M.mem a N) :
    ∃ m, Mstr_d M C S C N m ∧ Entry_d M m a S ∧ SplitMaster Z ω b C S N X m := by
  have cut r : M.IsRestrictionOf pairs b r b := ⟨(row_empty_l M (α := b) zero).graph, fun i s =>
    iff_of_false (fun ⟨v, _, hv⟩ => zero v hv) (fun hx => zero i hx.1)⟩
  obtain_dep ⟨K, quot⟩ := row_quot_exists_l zf row.base b C N
  obtain_dep ⟨τ, ct, nt, _⟩ := zf_check_l M zf row.base a
  have refl := below_refl_l row.order row.base master.2.1
  have mem := row_quot_check_l zf row.order row.base quot ha an row.base (cut a) ct row.base refl.2.2
  obtain_dep ⟨m, hm, pre, good, low, split⟩ := interval b master kept τ K quot nt mem
  have dec : Row_dec_d pairs b B R b C N τ b a b τ :=
    ⟨ha, an, row.base, cut a, ct, refl, eq_force_refl_l row.order zf row.base nt⟩
  have splice := row_splice_restore_l Z.1 (next.rows m hm).graph (row_empty_l M (α := b) zero).graph pre.2
  exact ⟨m, good, low a b τ b dec refl m splice, split⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
