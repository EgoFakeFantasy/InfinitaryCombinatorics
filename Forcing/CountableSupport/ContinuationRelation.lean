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

variable {ω A α B R b β C S D V H J p : M.Domain} {U : M.Domain → Prop}

variable (M : Structure.{u}) in
set_predicate Ready_d / ready_m (P C S V J q X) in M :=
  ⟪∃ t ∈ P, ∃ u ∈ P, entry_sat_l(u, t, S) ∧
    (∀ x ∈ C, entry_sat_l(q, x, V) → entry_sat_l(u, x, S)) ∧
    ∃ y, kpair_sat_l(y, q, X) ∧ entry_sat_l(y, t, J)⟫

def Ready (I : kpair_convention_l.Interpretation M) (B C S V J q X : M.Domain) (U : M.Domain → Prop) : Prop :=
  ∃ t u, Active M B C S U t ∧ Active M B C S U u ∧ Entry_d M u t S ∧
    (∀ x, M.mem x C → Entry_d M q x V → Entry_d M u x S) ∧
    ∃ y, I.Codes y q X ∧ Entry_d M y t J

/-- Pick a continuation set and an active condition on the next row.
That condition localizes the choice to all next-row generics through it. -/
theorem ready (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (row : Row_stage_d M α B R b) (next : Row_stage_d M β C S b)
    (first : Row_link_d pairs α B R C S) (last : Row_link_d pairs β C S D V)
    (L : Cond_order_d M D V D) (gen : Generic_d M B R B U)
    (table : Continuations Z ω A C S b D V H J)
    (nonempty : ∃ X, M.mem X A) (hp : Active M B D V U p)
    (stable : ∀ G, Generic_d M C S C G →
      Miller.CheckedAt Z (fun _ Y => PBase_d (pairing Y)) ω A b C S G →
      Active M C D V G p → ∃ X, M.mem X A ∧ Possible M ω C D V H p X G) :
    ∃ X, M.mem X A ∧ Ready pairs B C S V J p X U := by
  obtain_dep ⟨a, ha, rest⟩ := last.restrict p hp.1
  have pa := last.below p a hp.1 rest
  have act : Active M B C S U a := ⟨ha, fun x hx ax =>
    hp.2 x hx (L.trans p a x hp.1 (last.mem a ha) (last.mem x (first.mem x hx)) pa
      ((last.order a x ha (first.mem x hx)).mpr ax))⟩
  obtain_dep ⟨G, g, ga, all⟩ := extend Z enum onto row next.order first gen act
  have choice : ∃ X, M.mem X A ∧
      (Miller.CheckedAt Z (fun _ Y => PBase_d (pairing Y)) ω A b C S G →
        Possible M ω C D V H p X G) := by
    by_cases kept : Miller.CheckedAt Z (fun _ Y => PBase_d (pairing Y)) ω A b C S G
    · obtain_dep ⟨X, xa, can⟩ := stable G g kept ((active_iff Z last g hp.1 ha rest).mpr ga)
      exact ⟨X, xa, fun _ => can⟩
    obtain_dep ⟨X, xa⟩ := nonempty
    exact ⟨X, xa, fun h => (kept h).elim⟩
  obtain_dep ⟨X, xa, can⟩ := choice
  obtain_dep ⟨y, pair⟩ := (pairs).total p X
  obtain_dep ⟨t, gt, yt⟩ := (table p X y hp.1 xa pair G g).mpr can
  obtain_dep ⟨u, gu, ua, ut⟩ := g.directed a t ga gt
  refine ⟨X, xa, t, u, all t gt, all u gu, ut, ?_, y, pair, yt⟩
  intro x hx px
  have self : M.IsRestrictionOf pairs x x β := ⟨(last.rows x hx).graph,
    fun i z => ⟨fun iz => ⟨(last.rows x hx).domain i z iz, iz⟩, And.right⟩⟩
  exact next.order.trans u a x (g.proper u gu).1 ha hx ua
    (last.mono p x a x hp.1 (last.mem x hx) rest self px)

theorem realize (table : Continuations Z ω A C S b D V H J)
    (hp : M.mem p D) {X} (xa : M.mem X A) (ok : Ready pairs B C S V J p X U) :
    ∃ u, Active M B C S U u ∧ (∀ x, M.mem x C → Entry_d M p x V → Entry_d M u x S) ∧
      ∀ G, Generic_d M C S C G → G u →
        Miller.CheckedAt Z (fun _ Y => PBase_d (pairing Y)) ω A b C S G →
        Active M C D V G p ∧ Possible M ω C D V H p X G := by
  obtain_dep ⟨t, u, ht, hu, ut, below, y, pair, yt⟩ := ok
  refine ⟨u, hu, below, fun G g gu kept => ⟨⟨hp, fun x hx px =>
    g.upward u x gu hx (below x hx px)⟩, ?_⟩⟩
  exact (table p X y hp xa pair G g).mp ⟨t, g.upward u t gu ht.1 ut, yt⟩ kept

end RowQuotient

end InfinitaryCombinatorics.CountableSupport
