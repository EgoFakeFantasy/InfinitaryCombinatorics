import QuotientStability
import ContinuationTable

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

variable {ω A b δ F T γ D V H K p α B R : M.Domain}

/-- Localize a choice of Y at the first cut before fixing N or X.
In the absence of a preserving generic, the implication is vacuous
and the projection itself suffices. -/
theorem start_below (base : PBase_d pairs ω A)
    (sys : Row_system_d pairs δ F T b) (hd : Entry_d M γ D F) (hv : Entry_d M γ V T)
    (ha : M.mem α γ) (hb : Entry_d M α B F) (hr : Entry_d M α R T)
    (hp : M.mem p D) (stable : Stable Z ω A b F T γ D V H p α) :
    ∃ a u Y, M.mem a B ∧ M.IsRestrictionOf pairs a p α ∧ M.mem u B ∧ Entry_d M u a R ∧
      M.mem Y A ∧ ∀ G, Generic_d M B R B G → G u →
        Miller.CheckedAt Z (fun _ C => PBase_d (pairing C)) ω A b B R G →
        Possible M ω B D V H p Y G := by
  have ord := sys.conditions.1.mem ((sys.conditions.2.2 γ).mpr ⟨D, hd⟩)
  have link := sys.links α γ B R D V hb hr hd hv (ord.transitive.memberSubset ha)
  have row := sys.stages α B R hb hr
  obtain_dep ⟨a, hab, rest⟩ := link.restrict p hp
  by_cases ex : ∃ G, Generic_d M B R B G ∧ G a ∧
      Miller.CheckedAt Z (fun _ C => PBase_d (pairing C)) ω A b B R G
  case neg =>
    obtain_dep ⟨Y, ya, _⟩ := base.2.1 ω (fun _ h => h)
    exact ⟨a, a, Y, hab, rest, hab, row.order.refl a hab, ya, fun G g ga h =>
      (ex ⟨G, g, ga, h⟩).elim⟩
  obtain_dep ⟨G, g, ga, kept⟩ := ex
  have active := (active_iff Z link g hp hab rest).mpr ga
  obtain_dep ⟨Y, ya, can⟩ := stable α B R ha (fun _ h => h) hb hr G g kept p active
    ((sys.stages γ D V hd hv).order.refl p hp)
  obtain_dep ⟨J, table⟩ := continuation_table Z row ω A D V H
  obtain_dep ⟨y, code⟩ := (pairs).total p Y
  obtain_dep ⟨s, gs, ys⟩ := (table p Y y hp ya code G g).mpr (fun _ => can)
  obtain_dep ⟨u, gu, ua, us⟩ := g.directed a s ga gs
  exact ⟨a, u, Y, hab, rest, (g.proper u gu).1, ua, ya, fun U gen h =>
    (table p Y y hp ya code U gen).mp ⟨s, gen.upward u s h (g.proper s gs).1 us, ys⟩⟩

/-- A ground condition in the hull has a master extension at every
member row, by application of the interval lemma at zero. -/
theorem master_below {N u} (sys : Row_system_d pairs δ F T b)
    (hb : Entry_d M α B F) (hr : Entry_d M α R T) (bn : M.mem b N)
    (pil : Row_pil_stage_d pairs F T b N α) (hu : M.mem u B) (un : M.mem u N) :
    ∃ m, Below_d M B R B m u ∧ Mstr_d M B R B N m := by
  have sub : M.MemberSubset b α := fun i hi => (sys.empty i hi).elim
  have bd := sys.conditions.1
  have ad := (sys.conditions.2.2 α).mpr ⟨B, hb⟩
  have zero := bd.empty_mem_of_nonempty kp ⟨α, ad⟩ sys.empty
  obtain_dep ⟨B₀, hB⟩ := (sys.conditions.2.2 b).mp zero
  obtain_dep ⟨R₀, hR⟩ := (sys.relations.2.2 b).mp zero
  exact row_pil_ground_l zf sys.empty bn (sys.stages b B₀ R₀ hB hR)
    (fun q hq => (sys.stages α B R hb hr).rows q hq |>.graph)
    (pil b B₀ R₀ B R bn sub hB hR hb hr) hu un
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
