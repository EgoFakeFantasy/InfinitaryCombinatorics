import SplitRequests
import CheckedIteration
import RequestObstruction

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

open Miller

variable {ω A b δ F T γ D V : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U

/-- The outstanding one-step problem is entirely in the ground:
choose one splitter, initialize a definable state and extend it for
each scheduled row and bound. No assertion about generic extensions
appears in this premise. -/
def SplitSteps (ω A b F T γ D V : M.Domain) : Prop :=
  ∀ W H K p J, M.IsCartesianProduct pairs W ω ω → Bits M W D V H K →
    M.mem p D → Schedule M ω J →
    (∀ q, M.mem q D → Entry_d M q p V → ∀ j, M.mem j ω → ∀ i, M.mem i ω →
      ∃ r, M.mem r D ∧ Entry_d M r q V ∧ ∃ m, M.mem m ω ∧ M.mem i m ∧ RowHit_d M H j m r) →
    ∃ X, M.mem X A ∧ ∀ E C, M.IsSetFunctionFromTo pairs E ω C →
      (∀ k Y, Entry_d M k Y E → ∀ r, M.mem r Y ↔ M.mem r D ∧ SplitTask_d M ω H V p X J k r) →
      Serial Z ω b F T γ D V E

/-- It suffices to realize all the requests in a single generic.
This is also useful when a dense trace supplies the witnesses. -/
theorem split_of_hits (hw : M.IsOmega ω) (row : Row_stage_d M γ D V b)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (family : ∀ X, M.mem X A → M.MemberSubset X ω)
    (step : ∀ W H K p J, M.IsCartesianProduct pairs W ω ω → Bits M W D V H K →
      M.mem p D → Schedule M ω J →
      (∀ q, M.mem q D → Entry_d M q p V → ∀ j, M.mem j ω → ∀ i, M.mem i ω →
        ∃ r, M.mem r D ∧ Entry_d M r q V ∧ ∃ m, M.mem m ω ∧ M.mem i m ∧ RowHit_d M H j m r) →
      ∃ X G, M.mem X A ∧ Generic_d M D V D G ∧ G p ∧
        ∀ k, M.mem k ω → ∃ r, G r ∧ SplitTask_d M ω H V p X J k r)
    (gen : Generic_d M D V D U) :
    CheckedAt Z (fun L _ => OmegaSplit_d L) ω A b D V U := by
  obtain_dep ⟨s, gs⟩ := gen.inhabited
  have gb := gen.upward s b gs row.base (row.top s (gen.proper s gs).1)
  obtain_dep ⟨e, chk, full, inj⟩ := check_map_l row.order zf gen gb
  refine ⟨preserves_zfc_l row.order Z gen, e, chk, ?_, ?_⟩
  · intro X hx
    obtain ⟨x, h, rfl⟩ := (full A X).mp hx
    exact (subset_iff e inj full).mpr (family x h)
  intro Y many
  apply Classical.byContradiction
  intro no
  have fail : Unsplit_d (later) (e ω) (e A) Y :=
    ⟨many, fun X h ok => no ⟨X, h, ok⟩⟩
  obtain_dep ⟨p, t, hp, _, forced⟩ := force_obstruction Z
    (unsplit_m (.bound 2) (.bound 1) .newest) (unsplit_m_freeClosed _ _ _ rfl rfl rfl)
    Unsplit_d (fun L ex η => unsplit_sat_l L ex η (.bound 2) (.bound 1) .newest)
    row gen e chk fail
  obtain_dep ⟨W, prod⟩ := ZF.exists_cartesianProduct zf pairs ω ω
  obtain_dep ⟨H, K, bits, table⟩ := name_bits Z row.order W b t
  have opts := row_options_below Z enum onto row.order hp bits (by
    intro G g gp j hj i hi
    obtain_dep ⟨f, L, cf, full', inj', val, big, _⟩ := forced G g gp
    have mem {x y} : f x ∈ f y ↔ M.mem x y := image_member_l f inj' full'
    obtain_dep ⟨m, hm, im, a, pair, hit⟩ := big _ (mem.mpr hj) _ (mem.mpr hi)
    obtain ⟨n, hn, rfl⟩ := (full' ω m).mp hm
    obtain_dep ⟨c, code⟩ := (pairs).total j n
    have eq := kpair_unique_l _ (extension_ext_l row.order zf g) pair (image_kpair_l f full' code)
    have base := g.upward p b gp row.base (row.top p hp)
    obtain_dep ⟨r, gr, cr⟩ := (table G g base f cf L val c
      ((prod c).mpr ⟨j, hj, n, hn, code⟩)).1.mp (eq ▸ hit)
    exact ⟨n, hn, mem.mp im, r, gr, c, code, cr⟩)
  obtain_dep ⟨J, sch⟩ := schedule Z hw
  obtain_dep ⟨X, G, xa, g, gp, hits⟩ := step W H K p J prod bits hp sch opts
  obtain_dep ⟨f, L, cf, full', inj', val, _, unsplit⟩ := forced G g gp
  have mem {x y} : f x ∈ f y ↔ M.mem x y := image_member_l f inj' full'
  apply unsplit (f X) (mem.mpr xa)
  intro u hu v hv'
  obtain ⟨j, hj, rfl⟩ := (full' ω u).mp hu
  obtain ⟨i, hi, rfl⟩ := (full' ω v).mp hv'
  obtain_dep ⟨k, hk, idx⟩ := sch.1 j i hj hi
  obtain_dep ⟨r, gr, rs⟩ := hits k hk
  obtain_dep ⟨⟨m, hm, im, mx, a, ca, ar⟩, n, hn, ni, nx, c, cc, cr⟩ :=
    rs.2 j i idx
  have read := table G g (g.upward p b gp row.base (row.top p hp)) f cf L val
  exact ⟨⟨f m, mem.mpr hm, mem.mpr im, mem.mpr mx, f a, image_kpair_l f full' ca,
    (read a ((prod a).mpr ⟨j, hj, m, hm, ca⟩)).1.mpr ⟨r, gr, ar⟩⟩,
    f n, mem.mpr hn, mem.mpr ni, fun h => nx (mem.mp h), f c, image_kpair_l f full' cc,
    (read c ((prod c).mpr ⟨j, hj, n, hn, cc⟩)).1.mpr ⟨r, gr, cr⟩⟩

/-- Fusion criterion for simultaneous splitting at a limit.
The splitter belongs to the specified checked family. -/
theorem split_of_serial {n} {φ : BinarySchema (n+4)} {ρ : Env M n}
    (hw : M.IsOmega ω) (rule : Row_rule_d pairs true ω φ ρ)
    (it : Row_iteration_d pairs true ω b φ ρ δ F T)
    (lim : M.IsLimitOrdinal γ) (hd : Entry_d M γ D F) (hv : Entry_d M γ V T)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (family : ∀ X, M.mem X A → M.MemberSubset X ω)
    (step : SplitSteps Z ω A b F T γ D V)
    (gen : Generic_d M D V D U) :
    CheckedAt Z (fun L _ => OmegaSplit_d L) ω A b D V U := by
  apply split_of_hits Z hw (it.1.stages γ D V hd hv) enum onto family _ gen
  intro W H K p J prod bits hp sch opts
  obtain_dep ⟨X, xa, run⟩ := step W H K p J prod bits hp sch opts
  obtain_dep ⟨E, C, fn, tasks⟩ := split_graph Z ω D H V p X J
  obtain_dep ⟨o, _, ho⟩ := hw.1.1
  obtain_dep ⟨G, g, gp, hits⟩ := generic_requests Z hw rule it lim hd hv enum onto hp ho
    (fun Y r oy ry => ((tasks o Y oy r).mp ry).2.1) (run E C fn tasks)
  refine ⟨X, G, xa, g, gp, fun k hk => ?_⟩
  obtain_dep ⟨S, r, ks, gr, rs⟩ := hits k hk
  exact ⟨r, gr, ((tasks k S ks r).mp rs).2⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
