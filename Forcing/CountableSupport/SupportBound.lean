import YesMetaZFC.SetTheory.Card.Cofinality.Countable
import YesMetaZFC.Model.Forcing.Iteration.Proper.Extension

/-! Localization at a countable-support limit of uncountable cofinality.
The index of the last forcing is a member of the length of the row system.
All bounds, including countability, are internal to the ground model. -/

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

/-- Boundedness of countable subsets, without selecting a cofinality
ordinal. This form also works inside internal ordinal case analysis. -/
def BoundedLimit (ω γ : M.Domain) : Prop :=
  M.IsLimitOrdinal γ ∧ ∀ C, M.MemberSubset C γ → M.CardinalLessOrEqual pairs C ω →
    M.IsBoundedSubsetOfOrdinal C γ

theorem bounded_limit_of_large {ω γ cf} (hc : M.IsCofinality pairs cf γ)
    (large : M.mem ω cf) : BoundedLimit Z ω γ := by
  obtain_dep ⟨_, seq⟩ := hc.hasCofinalSequence
  exact ⟨seq.isLimitOrdinal, fun _ sub size => ZF.small_subset_bounded_l pairs zf hc sub large size⟩

theorem bounded_limit_of_not_omega {ω γ} (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal γ)
    (no : ¬ M.IsCofinality pairs ω γ) : BoundedLimit Z ω γ := by
  refine ⟨lim, fun C sub size => ?_⟩
  exact (Structure.bounded_or_cofinalSubset zf lim sub).resolve_right
    (fun cof => no ((ZF.cf_omega_countable_l pairs zf hw).mpr ⟨C, cof, size⟩))

/-- One cut works for the entire old countable family, including the empty family.
No regularity of the limit ordinal is needed. -/
theorem common_cut_bounded {ω δ F G b γ D V A}
    (sys : Row_system_d pairs δ F G b) (supp : Row_system_supp_d pairs true ω F)
    (hw : M.IsOmega ω) (lim : BoundedLimit Z ω γ)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V G)
    (sub : M.MemberSubset A D) (small : M.CardinalLessOrEqual pairs A ω) :
    ∃ α B R, M.mem α γ ∧ Entry_d M α B F ∧ Entry_d M α R G ∧
      M.MemberSubset A B ∧ Row_link_d pairs α B R D V := by
  obtain_dep ⟨C, coords, count⟩ := row_countable_coords_l Z hw small
    (fun p hp => supp γ D hd p (sub p hp))
  have dom : M.MemberSubset C γ := by
    intro i hi
    obtain_dep ⟨p, hp, s, entry⟩ := (coords i).mp hi
    exact ((sys.stages γ D V hd hv).rows p (sub p hp)).domain i s entry
  obtain_dep ⟨β, hβ, bound⟩ := (lim.2 C dom count).exists_bound
  obtain_dep ⟨α, hα, step⟩ := lim.1.2.2 β hβ
  have inc := lim.1.1.transitive.memberSubset hα
  have cut : M.MemberSubset C α := fun i hi =>
    (bound i hi).elim (fun eq => eq.symm ▸ step)
      (fun lt => (lim.1.1.mem hα).transitive β step i lt)
  have ha := sys.conditions.1.transitive γ ((sys.conditions.2.2 γ).mpr ⟨D, hd⟩) α hα
  obtain_dep ⟨B, hB⟩ := (sys.conditions.2.2 α).mp ha
  obtain_dep ⟨R, hR⟩ := (sys.relations.2.2 α).mp ha
  have link := sys.links α γ B R D V hB hR hd hv inc
  refine ⟨α, B, R, hα, hB, hR, ?_, link⟩
  intro p hp
  obtain_dep ⟨q, hq, rest⟩ := link.restrict p (sub p hp)
  have self : M.IsRestrictionOf pairs p p α :=
    ⟨((sys.stages γ D V hd hv).rows p (sub p hp)).graph, fun i t =>
      ⟨fun hit => ⟨cut i ((coords i).mpr ⟨p, hp, t, hit⟩), hit⟩, And.right⟩⟩
  have eq : q = p := entry_ext_l M zf.1 rest.1 self.1
    (fun i t => (rest.2 i t).trans (self.2 i t).symm)
  exact eq ▸ hq

theorem common_cut {ω δ F G b γ D V cf A}
    (sys : Row_system_d pairs δ F G b) (supp : Row_system_supp_d pairs true ω F)
    (hw : M.IsOmega ω) (hc : M.IsCofinality pairs cf γ) (large : M.mem ω cf)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V G)
    (sub : M.MemberSubset A D) (small : M.CardinalLessOrEqual pairs A ω) :
    ∃ α B R, M.mem α γ ∧ Entry_d M α B F ∧ Entry_d M α R G ∧
      M.MemberSubset A B ∧ Row_link_d pairs α B R D V :=
  common_cut_bounded Z sys supp hw (bounded_limit_of_large Z hc large) hd hv sub small

theorem pull_eq {B j : M.Domain} (graph : ∀ p q, Entry_d M p q j ↔ M.mem p B ∧ q = p)
    (U : M.Domain → Prop) : Pull_generic_d M j U = fun p => M.mem p B ∧ U p := by
  funext p
  apply propext
  constructor
  · rintro ⟨q, edge, hq⟩
    obtain ⟨hp, rfl⟩ := (graph p q).mp edge
    exact ⟨hp, hq⟩
  · exact fun h => ⟨p, (graph p p).mpr ⟨h.1, rfl⟩, h.2⟩

/-- A stage cut induces a genuine generic for the earlier forcing. -/
theorem prefix_generic {α B R D V} (O : Cond_order_d M B R B) (L : Cond_order_d M D V D)
    (link : Row_link_d pairs α B R D V) {U : M.Domain → Prop} (gen : Generic_d M D V D U) :
    Generic_d M B R B (fun p => M.mem p B ∧ U p) := by
  obtain_dep ⟨j, graph, reg⟩ := row_link_embed_l zf link
  have g := reg_generic_l O L zf reg gen (reg.pull_inhabited_l O zf gen)
  exact pull_eq graph U ▸ g

end InfinitaryCombinatorics.CountableSupport
