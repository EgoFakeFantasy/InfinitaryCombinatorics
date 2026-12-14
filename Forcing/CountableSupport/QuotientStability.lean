import QuotientDenial

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

variable {ω A α B R b D V H K p : M.Domain} {U : M.Domain → Prop}

/-- Localize a failure in one prefix extension to a terminal
strengthening. The new condition works for every prefix generic
accepting it, regardless of whether the base survives there. -/
theorem localize (row : Row_stage_d M α B R b) (link : Row_link_d pairs α B R D V)
    (gen : Generic_d M B R B U) (hp : Active M B D V U p)
    (fail : ∀ X, M.mem X A → ¬ Possible M ω B D V H p X U) :
    ∃ q, M.mem q D ∧ Entry_d M q p V ∧
      ∀ G, Generic_d M B R B G → Active M B D V G q →
        ∀ X, M.mem X A → ¬ Possible M ω B D V H p X G := by
  obtain_dep ⟨w, cw, _⟩ := zf_check_l M zf row.base ω
  obtain_dep ⟨a, ca, _⟩ := zf_check_l M zf row.base A
  obtain_dep ⟨c, cc, _⟩ := zf_check_l M zf row.base B
  obtain_dep ⟨d, cd, _⟩ := zf_check_l M zf row.base D
  obtain_dep ⟨v, cv, _⟩ := zf_check_l M zf row.base V
  obtain_dep ⟨h, ch, _⟩ := zf_check_l M zf row.base H
  obtain_dep ⟨r, cr, _⟩ := zf_check_l M zf row.base p
  obtain_dep ⟨t, gt⟩ := gname_exists_l zf row.base
  obtain_dep ⟨s, gs, forced⟩ := (denial_truth Z row gen cw ca cc cd cv ch cr gt).mpr fail
  obtain_dep ⟨x, hx, rest⟩ := link.restrict p hp.1
  have gx := (active_iff Z link gen hp.1 hx rest).mp hp
  obtain_dep ⟨u, gu, ux, us⟩ := gen.directed x s gx gs
  have ub := (gen.proper u gu).1
  obtain_dep ⟨q, splice⟩ := row_splice_exists_l M zf α u p
  obtain ⟨qd, qp, qu⟩ := link.splice p x u q hp.1 rest ub ux splice
  refine ⟨q, qd, qp, fun G g active => ?_⟩
  exact (denial_truth Z row g cw ca cc cd cv ch cr gt).mp
    ⟨s, g.upward u s (active.2 u ub qu) (gen.proper s gs).1 us, forced⟩

variable {δ F T γ : M.Domain}

/-- A uniform orientation on a tail of the iteration. The quantifiers
range over all generics preserving the base, including those not
extending a particular generic used to find the strengthening. -/
def Stable (ω A b F T γ D V H p α : M.Domain) : Prop :=
  ∀ j C S, M.mem j γ → M.MemberSubset α j → Entry_d M j C F → Entry_d M j S T →
    ∀ G, Generic_d M C S C G →
      Miller.CheckedAt Z (fun _ Y => PBase_d (pairing Y)) ω A b C S G →
      ∀ r, Active M C D V G r → Entry_d M r p V →
        ∃ X, M.mem X A ∧ Possible M ω C D V H r X G

/-- Blass–Shelah §4, reduction to Hypothesis 4.3. For every initial
condition a single strengthening, cut and colour work. Only the
application at a cut uses preservation of the base there. -/
theorem stabilize (hw : M.IsOmega ω) (sys : Row_system_d pairs δ F T b)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V T) (start : M.mem b γ)
    (bits : Bits M ω D V H K) (hp : M.mem p D) (A : M.Domain) :
    ∃ q α, M.mem q D ∧ Entry_d M q p V ∧ M.mem α γ ∧
      (Stable Z ω A b F T γ D V H q α ∨ Stable Z ω A b F T γ D V K q α) := by
  have L := (sys.stages γ D V hd hv).order
  by_cases ok : Stable Z ω A b F T γ D V H p b
  · exact ⟨p, b, hp, L.refl p hp, start, .inl ok⟩
  have counter : ∃ i B R, M.mem i γ ∧ Entry_d M i B F ∧ Entry_d M i R T ∧
      ∃ U, Generic_d M B R B U ∧ ∃ s, Active M B D V U s ∧ Entry_d M s p V ∧
        ∀ X, M.mem X A → ¬ Possible M ω B D V H s X U := by
    apply Classical.byContradiction
    intro no
    apply ok
    intro i B R hi _ hb hr U gen _ s hs sp
    apply Classical.byContradiction
    exact fun fail => no ⟨i, B, R, hi, hb, hr, U, gen, s, hs, sp,
      fun X xa yes => fail ⟨X, xa, yes⟩⟩
  obtain_dep ⟨i, B, R, hi, hb, hr, U, gen, s, hs, sp, fail⟩ := counter
  have ord := sys.conditions.1.mem ((sys.conditions.2.2 γ).mpr ⟨D, hd⟩)
  have early := sys.stages i B R hb hr
  have link := sys.links i γ B R D V hb hr hd hv (ord.transitive.memberSubset hi)
  obtain_dep ⟨q, hq, qs, fixed⟩ := localize Z early link gen hs fail
  refine ⟨q, i, hq, L.trans q s p hq hs.1 hp qs sp, hi, Or.inr ?_⟩
  intro j C S hj ij hc ht G g kept r active rq
  have row := sys.stages j C S hc ht
  have before := sys.links i j B R C S hb hr hc ht ij
  have after := sys.links j γ C S D V hc ht hd hv (ord.transitive.memberSubset hj)
  have cut := prefix_generic Z early.order row.order before g
  have denied := fixed _ cut ⟨hq, fun x hx qx =>
    ⟨hx, active.2 x (before.mem x hx) (L.trans r q x active.1 hq (link.mem x hx) rq qx)⟩⟩
  exact switch_side Z hw row L after g bits kept before.mem (fun x hx gx => ⟨hx, gx⟩)
    hs.1 denied active (L.trans r q s active.1 hq hs.1 rq qs)

end RowQuotient

end InfinitaryCombinatorics.CountableSupport
