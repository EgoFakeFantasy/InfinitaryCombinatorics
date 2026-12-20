import MadDominatingImage

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Mathias

variable {ω δ F K γ D V b α B R : M.Domain} {U : M.Domain → Prop} {ρ : Env M 0}
local_alias "earlier" => extension_l M zf B R B (fun p => M.mem p B ∧ U p)
local_alias "later" => extension_l M zf D V D U
local_alias "iter" => Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula)) ρ δ F K

/-- The first coordinate past α is available in every later row.
In particular γ may be α + 1; there is no cofinality assumption. -/
theorem dominates_after (hw : M.IsOmega ω) (it : iter) (ha : M.mem α γ)
    (hb : Entry_d M α B F) (hr : Entry_d M α R K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (ez : (later).Models ZFC) {j} (h : PrefixMap Z B R D V U j)
    {w} (wn : (earlier).IsOmega w) :
    (later).IsOmega (j w) ∧ ∃ g, (later).IsSetFunctionFromTo (pairing ez) g (j w) (j w) ∧
      ∀ f, (earlier).IsSetFunctionFromTo (pairing h.zfc) f w w → Strict_d (later) (j w) (j f) g := by
  have ord := it.1.conditions.1.mem ((it.1.conditions.2.2 γ).mpr ⟨D, hd⟩)
  obtain_dep ⟨β, succ⟩ := KP.exists_successor kp α
  have le : M.MemberSubset β γ := by
    intro i hi
    rcases (succ i).mp hi with lt | eq
    · exact ord.transitive α ha i lt
    exact (Z.1.eq_of_same_members i α eq).symm ▸ ha
  have next : ∃ C S, Entry_d M β C F ∧ Entry_d M β S K := by
    rcases Structure.IsOrdinal.trichotomy Z.1 (KP.successor_isOrdinal kp (ord.mem ha) succ)
      ord (KP.difference_exists_d kp) (KP.intersection_exists_d kp β γ) with eq | lt | gt
    · have same := Z.1.eq_of_same_members β γ eq
      subst β
      exact ⟨D, V, hd, hv⟩
    · exact prefix_rows Z it.1 hd lt
    exact (KP.mem_irrefl_d kp γ (le γ gt)).elim
  obtain_dep ⟨C, S, hc, hs⟩ := next
  obtain_dep ⟨η, sat, H, sub, generic⟩ :=
    factor_at Z hw presentation.projections.toOrdered it succ le hb hr hc hs hd hv gen h
  obtain_dep ⟨v, vn, pos⟩ := (formula_iff h.zfc η).mp sat
  have eq := h.zfc.1.eq_of_same_members v w (fun i => ⟨vn.2 _ wn.1 i, wn.2 _ vn.1 i⟩)
  subst v
  obtain_dep ⟨t, nt⟩ := ZF.exists_omega (ZFC.models_zf_l ez)
  have same := PrefixMap.same_omega Z h (it.1.stages γ D V hd hv).order gen wn nt
  subst t
  exact ⟨nt, dominates h.zfc ez wn pos j h.injective h.full nt sub generic⟩

/-- Every MAD of the actual intermediate extension is destroyed in the
final quotient, via the very prefix map that evaluates its names. -/
theorem destroys_prefix_mad (hw : M.IsOmega ω) (it : iter) (ha : M.mem α γ)
    (hb : Entry_d M α B F) (hr : Entry_d M α R K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    {j} (h : PrefixMap Z B R D V U j)
    {w A} (wn : (earlier).IsOmega w) (mad : MadFamily_d (pairing h.zfc) w A) :
    LosesMad_d (later) (j w) (j A) := by
  have ez := preserves_zfc_l (it.1.stages γ D V hd hv).order Z gen
  obtain_dep ⟨nat, g, fg, dom⟩ := dominates_after Z hw it ha hb hr hd hv gen ez h wn
  exact Mad.loses_of_dominating h.zfc ez j h.injective h.full nat fg
    (fun f hf => Strict_d.le (dom f hf)) mad

end Mathias

end InfinitaryCombinatorics.CountableSupport
