import SplitRequests
import QuotientGeneric

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

variable {ω A X N H B D V R α b q j : M.Domain}

/-- Choose one splitter in the designated family before any quotient
generic is specified. Countability is internal to the ground. -/
theorem split_hull (hw : M.IsOmega ω) (fam : OmegaSplit_d M ω A)
    (small : M.CardinalLessOrEqual pairs N ω) :
    ∃ X, M.mem X A ∧ ∀ Y, M.mem Y N → InfiniteReal_d M ω Y → Split_d M ω Y X := by
  let ρ := (Definable.nilEnv ω).push ω
  let φ : UnarySchema 1 := { code := closedₛ infiniteReal_m (.bound 1) .newest }
  obtain_dep ⟨I, cut⟩ := ZF.separation_exists_d zf φ ρ N
  have law Y : M.mem Y I ↔ M.mem Y N ∧ InfiniteReal_d M ω Y :=
    (cut Y).trans (and_congr Iff.rfl (readₛ infiniteReal_sat_l M (ρ.push Y) (.bound 1) .newest))
  obtain_dep ⟨f, hf⟩ := ZF.exists_inclusionInjection zf pairs
    (show M.MemberSubset I N from fun Y h => ((law Y).mp h).1)
  obtain_dep ⟨g, hg⟩ := small
  have count := ZF.exists_compositionInjection zf pairs hf hg
  let η := Definable.nilEnv ω
  let ψ : BinarySchema 0 := { code := closedₛ .mem .newest (.bound 1) }
  obtain_dep ⟨T, _, rows⟩ := name_rows_l M kp (ZF.separates_l zf) ψ η ω I
  have read a m : ψ.denote η a m ↔ M.mem m a := by
    simp only [ψ, schema_eval, Formula.satisfies_mem_iff]
    rfl
  obtain_dep ⟨X, xa, good⟩ := OmegaSplit_d.indexed Z hw fam (R := T) count (by
    intro Y hy i hi
    have big := ((law Y).mp hy).2
    obtain_dep ⟨m, my, im⟩ := big.2 i hi
    have hm := big.1 m my
    exact ⟨m, hm, im, (rows Y m).mpr ⟨hy, hm, (read Y m).mpr my⟩⟩)
  refine ⟨X, xa, fun Y yn big i hi => ?_⟩
  obtain_dep ⟨⟨m, _, im, mx, ym⟩, n, _, ni, nx, yn'⟩ := good Y ((law Y).mpr ⟨yn, big⟩) i hi
  exact ⟨⟨m, (read Y m).mp ((rows Y m).mp ym).2.2, im, mx⟩,
    n, (read Y n).mp ((rows Y n).mp yn').2.2, ni, nx⟩

variable (M : Structure.{u}) in
set_predicate Reach_d / reach_m (ω H j i r) in M :=
  ⟪∃ m ∈ ω, i ∈ m ∧ rowHit_sat_l(H, j, m, r)⟫

def RichRows (M : Structure.{u}) (ω D V H p : M.Domain) : Prop :=
  ∀ q, M.mem q D → Entry_d M q p V → ∀ j, M.mem j ω → ∀ i, M.mem i ω →
    ∃ r, M.mem r D ∧ Entry_d M r q V ∧ Reach_d M ω H j i r

/-- The unbounded choice of positions survives restriction to a
prefix generic. No countability assumption on the ambient model. -/
theorem rich_active (row : Row_stage_d M α B R b) (O : Cond_order_d M D V D)
    (link : Row_link_d pairs α B R D V) {U} (gen : Generic_d M B R B U)
    {p} (rich : RichRows M ω D V H p) (active : Active M B D V U q)
    (qp : Entry_d M q p V) (hp : M.mem p D) (hj : M.mem j ω) {i} (hi : M.mem i ω) :
    ∃ r, Active M B D V U r ∧ Entry_d M r q V ∧ Reach_d M ω H j i r := by
  let η := ((((Definable.nilEnv ω).push ω).push H).push j).push i
  let φ : UnarySchema 4 := {
    code := closedₛ reach_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨Y, cut⟩ := ZF.separation_exists_d zf φ η D
  have law r : M.mem r Y ↔ M.mem r D ∧ Reach_d M ω H j i r :=
    (cut r).trans (and_congr Iff.rfl
      (readₛ reach_sat_l M Z.1 (η.push r) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest))
  obtain_dep ⟨s, hs, sq, yes | no⟩ := meet_or_avoid Z row O link gen Y active
  · exact ⟨s, hs, sq, ((law s).mp yes).2⟩
  obtain_dep ⟨r, rd, rs, hit⟩ := rich s hs.1 (O.trans s q p hs.1 active.1 hp sq qp) j hj i hi
  exact (no r rd rs ((law r).mpr ⟨rd, hit⟩)).elim
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
