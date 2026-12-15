import BaseSplice

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

variable (M : Structure.{u}) in
set_predicate BelowMark_d / belowMark_m (B R J y t) in M :=
  ⟪∃ v ∈ B, entry_sat_l(t, v, R) ∧ entry_sat_l(y, v, J)⟫

/- At s, every generic which also accepts r in the quotient must
meet the table for (r,X). The first stage uses the actual master
as s. Later moves work below every s. -/
variable (M : Structure.{u}) in
set_predicate LiveAt_d / liveAt_m (B R V J s X r) in M :=
  ⟪∃ a ∈ B, entry_sat_l(r, a, V) ∧ ∃ y, kpair_sat_l(y, r, X) ∧
    ∀ z ∈ B, entry_sat_l(z, s, R) → entry_sat_l(z, a, R) →
      ∃ t ∈ B, entry_sat_l(t, z, R) ∧ belowMark_sat_l(B, R, J, y, t)⟫

variable {ω A α B R b D V H J s X r : M.Domain}

theorem live_of_generics (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (row : Row_stage_d M α B R b) (table : Continuations Z ω A B R b D V H J)
    (rd : M.mem r D) (xa : M.mem X A) {a} (ha : M.mem a B) (ra : Entry_d M r a V)
    (hs : M.mem s B) (ok : ∀ G, Generic_d M B R B G → G s → G a →
      Miller.CheckedAt Z (fun _ C => PBase_d (pairing C)) ω A b B R G →
        Possible M ω B D V H r X G) :
    LiveAt_d M B R V J s X r := by
  obtain_dep ⟨y, pair⟩ := (pairs).total r X
  refine ⟨a, ha, ra, y, pair, fun z hz zs za => ?_⟩
  obtain_dep ⟨G, gen, gz⟩ := internal_generic_l row.order enum onto hz
    (fun h => KP.mem_irrefl_d kp B (h ▸ hz))
  obtain_dep ⟨v, gv, yv⟩ := (table r X y rd xa pair G gen).mpr
    (ok G gen (gen.upward z s gz hs zs) (gen.upward z a gz ha za))
  obtain_dep ⟨t, gt, tz, tv⟩ := gen.directed z v gz gv
  exact ⟨t, (gen.proper t gt).1, tz, v, (gen.proper v gv).1, tv, yv⟩

theorem possible_of_live (row : Row_stage_d M α B R b)
    (table : Continuations Z ω A B R b D V H J)
    {G} (gen : Generic_d M B R B G) (gs : G s)
    (kept : Miller.CheckedAt Z (fun _ C => PBase_d (pairing C)) ω A b B R G)
    (active : Active M B D V G r) (xa : M.mem X A) (live : LiveAt_d M B R V J s X r) :
    Possible M ω B D V H r X G := by
  obtain_dep ⟨a, ha, ra, y, pair, dense⟩ := live
  obtain_dep ⟨z, gz, zs, za⟩ := gen.directed s a gs (active.2 a ha ra)
  let η := ((((Definable.nilEnv y).push B).push R).push J).push y
  let φ : UnarySchema 4 := {
    code := closedₛ belowMark_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨E, cut⟩ := ZF.separation_exists_d zf φ η B
  have law t : M.mem t E ↔ M.mem t B ∧ BelowMark_d M B R J y t :=
    (cut t).trans (and_congr Iff.rfl
      (readₛ belowMark_sat_l M Z.1 (η.push t) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest))
  obtain_dep ⟨t, gt, te⟩ := gen.meets z gz E (by
    intro u hu
    have tr := row.order.trans u z
    obtain_dep ⟨v, hv, vu, mark⟩ := dense u hu.1
      (tr s hu.1 (gen.proper z gz).1 (gen.proper s gs).1 hu.2.2 zs)
      (tr a hu.1 (gen.proper z gz).1 ha hu.2.2 za)
    exact ⟨v, ⟨hv, fun h => KP.mem_irrefl_d kp B (h ▸ hv), vu⟩, (law v).mpr ⟨hv, mark⟩⟩)
  obtain_dep ⟨v, hv, tv, yv⟩ := ((law t).mp te).2
  exact (table r X y active.1 xa pair G gen).mp ⟨v, gen.upward t v gt hv tv, yv⟩ kept
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
