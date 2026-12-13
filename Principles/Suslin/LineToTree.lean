import GapOrder

/-! A cofinal branch would discard an open interval at every height.
All intervals, including those at nonstandard heights, are collected by
one internal relation. -/

namespace InfinitaryCombinatorics.Suslin

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Pmax.Prep
universe u


section
variable (M : Structure.{u})

set_predicate Discard[M] / discard_m (κ X L F B i z) in M :=
  ⟪(∃ x ∈ B, Mark(F, i, x) ∧ InGap(κ, X, L, F, x, z)) ∧
    ∀ j ∈ κ, i ∈ j → ∀ y ∈ B, Mark(F, j, y) → ¬ InGap(κ, X, L, F, y, z)⟫

end

variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kpair_interpretation_l M (And.left C) (KP.exists_pair K)
variable {ω κ X L F i j x y z A B U V : M.Domain}
include C

variable {P R H : M.Domain}
theorem noGapBranch (hw : M.IsOmega ω) (hk : M.IsHartogsNumber I κ ω)
    (o : DenseOrder M X L) (cc : LineCCC I ω X L) (m : Marking M X L F κ)
    (gap : ∀ x y, Entry_d M x y R → InGap M κ X L F y x)
    (level : ∀ x i, Entry_d M x i H → Mark M F i x)
    (br : Branch_d M κ P R H B) : False := by
  let ρ : Env M 5 := ⟨fun i => [κ,X,L,F,B].get i, fun _ => κ⟩
  let φ : BinarySchema 5 := {
    code := closedₛ discard_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest }
  obtain ⟨G, g⟩ := rowsOn C φ ρ κ X
  have mem i (hi : M.mem i κ) z (hz : M.mem z X) : Entry_d M i z G ↔ Discard M κ X L F B i z :=
    (g i hi z hz).trans (by exact readₛ discard_sat_l M C.1 ..)
  apply KP.mem_irrefl_d K κ
  apply (hk.2 κ hk.1).mpr
  refine cc κ G (fun i hi => ?_) ?_
  · obtain_dep ⟨x, bx, ex⟩ := br.2.2 i hi
    have xi := level x i ex
    obtain ⟨d, hd⟩ := ZF.exists_identityBijection Z I ω
    have lim := (ZFC.hartogs_regular_l I C hw ⟨ZF.omega_cardinal_l I Z hw, d, hd.1⟩ hk).isLimitOrdinal
    obtain_dep ⟨k, hkk, ik⟩ := lim.2.2 i hi
    obtain_dep ⟨y, by', ey⟩ := br.2.2 k hkk
    have yk := level y k ey
    obtain ⟨V, hv⟩ := m.past k hkk
    have xv := (hv x).mpr ⟨i, ik, xi⟩
    obtain ⟨U, hu⟩ := m.past i hi
    obtain_dep ⟨px, a, ha, b, hb, ax, xb, xa, xb'⟩ := m.live i hi U hu x xi
    have drop z (hz : M.mem z X) (az : Entry_d M a z L) (zb : Entry_d M z b L)
        (split : ¬ (Entry_d M y x L ↔ Entry_d M z x L)) : Entry_d M i z G := by
      have xz := betweenCut o (m.sub hk.1 hi hu) ha hb hz az zb xa xb'
      have lz : Live M X L U z := ⟨a, ha, b, hb, az, zb, xz.symm.trans xa, xz.symm.trans xb'⟩
      refine (mem i hi z hz).mpr ⟨⟨x, bx, xi, i, hi, xi, U, hu, lz, xz⟩, ?_⟩
      intro j hj ij t bt tj tz
      obtain ⟨W, hW⟩ := m.past j hj
      have xw := (hW x).mpr ⟨i, ij, xi⟩
      apply split
      refine Iff.trans ?_ ((gapRead C o hk.1 m hj hW tj tz).2 x xw)
      rcases br.2.1 y by' t bt with yt | ty
      · exact ((gapRead C o hk.1 m hj hW tj (gap y t yt)).2 x xw).symm
      · exact (gapRead C o hk.1 m hkk hv yk (gap t y ty)).2 x xv
    by_cases yx : Entry_d M y x L
    · refine ⟨x, px, b, hb, xb, fun z hz xz zb =>
        drop z hz (o.2.1 a ha x px z hz ax xz) zb ?_⟩
      exact fun same => o.1 x px (o.2.1 x px z hz x px xz (same.mp yx))
    · refine ⟨a, ha, x, px, ax, fun z hz az zx =>
        drop z hz az (o.2.1 z hz x px b hb zx xb) ?_⟩
      exact fun same => yx (same.mpr zx)
  intro i hi j hj z hz iz jz
  obtain_dep ⟨⟨x, bx, xi, xz⟩, left⟩ := (mem i hi z hz).mp iz
  obtain_dep ⟨⟨y, by', yj, yz⟩, right⟩ := (mem j hj z hz).mp jz
  rcases hk.1.wellOrder.linear.compare i hi j hj with eq | ij | ji
  · exact C.1.eq_of_same_members i j eq
  · exact False.elim (left j hj ij y by' yj yz)
  · exact False.elim (right i hi ji x bx xi xz)

/-- This direction does not require completeness or the absence of endpoints. -/
theorem lineToTree (hw : M.IsOmega ω) (hk : M.IsHartogsNumber I κ ω)
    (o : DenseOrder M X L) (cc : LineCCC I ω X L) (ns : ¬ SeparableOrder I ω X L) :
    ∃ P R H, Tree_d M κ P R H ∧ Ccc_d M I ω P R P ∧ ¬ ∃ B, Branch_d M κ P R H B := by
  obtain ⟨F, m⟩ := marking C X L hk.1
  obtain_dep ⟨P, R, H, t, c, gap, level⟩ := gapTree C hw hk o cc ns m
  exact ⟨P, R, H, t, c, fun ⟨_, br⟩ => noGapBranch C hw hk o cc m gap level br⟩

theorem lineSH_of_SH (h : SH_d I) : LineSH I := by
  obtain_dep ⟨w, k, hw, hk, branch⟩ := h
  refine ⟨w, hw, fun X L o cc => Classical.byContradiction fun ns => ?_⟩
  obtain_dep ⟨P, R, H, t, c, none⟩ := lineToTree C hw hk o.1 cc ns
  exact none (branch P R H t c)

end InfinitaryCombinatorics.Suslin
