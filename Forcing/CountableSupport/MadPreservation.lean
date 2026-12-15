import MadTrace
import YesMetaZFC.SetTheory.Definitional.Project.ClosedEnv

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Mad

open RowQuotient Miller YesMetaZFC.SetTheory.Internal

variable (I : kpair_convention_l.Interpretation M) in
set_predicate BadRows_d / badRows_m (w A Y) in M using I :=
  ⟪positiveRows_sat_l(w, A, Y) ∧ ∀ X ∈ A, ¬ hitsRows_sat_l(w, Y, X)⟫

/- The obstruction lemma is polymorphic in the extension, before it
gets a proof that the extension has pairing. Supply a closed formula
first; use its set interpretation only under the actual ZFC witness. -/
private def fails (E : Structure.{u}) (w A Y : E.Domain) : Prop :=
  Formula.satisfies ((((Definable.nilEnv w).push w).push A).push Y)
    (badRows_m (.bound 2) (.bound 1) .newest)

private theorem fails_iff (w A Y : M.Domain) :
    fails M w A Y ↔ BadRows_d pairs w A Y :=
  badRows_sat_l pairs Z.1 ((((Definable.nilEnv w).push w).push A).push Y)
    (.bound 2) (.bound 1) .newest

variable {ω A b δ F T γ D V : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U

/-- Maximality is not presumed at any prefix or limit. Every new list
of positive sets is tested against one and the same checked member. -/
theorem one_hit_of_trace {n} {φ : BinarySchema (n+4)} {ρ : Env M n}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (fam : OneHit_d pairs ω A)
    (rule : Row_rule_d pairs true ω φ ρ) (pr : Row_pr_rule_d pairs φ ρ)
    (it : Row_iteration_d pairs true ω b φ ρ δ F T)
    (bg : M.mem b γ) (hd : Entry_d M γ D F) (hv : Entry_d M γ V T)
    (next : LiftedTraceSuccessors Z ω b δ F T γ D V) (gen : Generic_d M D V D U) :
    CheckedAt Z (fun _ C => OneHit_d (pairing C)) ω A b D V U := by
  have row := it.1.stages γ D V hd hv
  obtain_dep ⟨s, gs⟩ := gen.inhabited
  have gb := gen.upward s b gs row.base (row.top s (gen.proper s gs).1)
  obtain_dep ⟨e, chk, full, inj⟩ := check_map_l row.order zf gen gb
  have sz := preserves_zfc_l row.order Z gen
  refine ⟨sz, e, chk, ?_⟩
  intro Y pos
  apply Classical.byContradiction
  intro no
  have fail : fails (later) (e ω) (e A) Y :=
    (fails_iff sz _ _ _).mpr ⟨pos, fun X h ok => no ⟨X, h, ok⟩⟩
  obtain_dep ⟨p, t, hp, _, forced⟩ := force_obstruction Z
    (badRows_m (.bound 2) (.bound 1) .newest) (badRows_m_freeClosed _ _ _ rfl rfl rfl)
    fails (fun L _ η => by
      apply Formula.closed_env_l _ (badRows_m_freeClosed _ _ _ rfl rfl rfl)
      exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))))
    row gen e chk fail
  obtain_dep ⟨W, prod⟩ := ZF.exists_cartesianProduct zf pairs ω ω
  obtain_dep ⟨H, K, bits, table⟩ := name_bits Z row.order W b t
  have rich : Rich Z ω A D V H p := by
    intro q qd qp j hj i hi k hk B sub size
    obtain_dep ⟨G, g, gq⟩ := internal_generic_l row.order enum onto qd
      (fun h => KP.mem_irrefl_d kp D (h ▸ qd))
    have gp := g.upward q p gq hp qp
    obtain_dep ⟨f, L, cf, full', inj', val, bad⟩ := forced G g gp
    have ez := preserves_zfc_l row.order Z g
    have many := ((fails_iff ez _ _ _).mp bad).1
    have mem {x y} : f x ∈ f y ↔ M.mem x y := image_member_l f inj' full'
    obtain_dep ⟨a, ia⟩ := size
    obtain_dep ⟨m, hm, im, u, out⟩ := many _ (mem.mpr hj) _ (mem.mpr hi) _ (mem.mpr hk)
      (f B) ((subset_iff f inj' full').mpr sub) ⟨f a, image_injection_l f inj' full' ia⟩
    obtain ⟨l, hl, rfl⟩ := (full' ω m).mp hm
    obtain_dep ⟨v, pair, hit⟩ := u
    obtain_dep ⟨c, code⟩ := (pairs).total j l
    have eq := kpair_unique_l _ ez.1 pair (image_kpair_l f full' code)
    have base := g.upward p b gp row.base (row.top p hp)
    obtain_dep ⟨r, gr, cr⟩ := (table G g base f cf L val c
      ((prod c).mpr ⟨j, hj, l, hl, code⟩)).1.mp (eq ▸ hit)
    obtain_dep ⟨s', gs', sq, sr⟩ := g.directed q r gq gr
    have sd := (g.proper s' gs').1
    exact ⟨s', sd, sq, l, hl, mem.mp im,
      ⟨c, code, (bits.down r s' (g.proper r gr).1 sd sr c).1 cr⟩,
      fun x h lmem => out _ (mem.mpr h) (mem.mpr lmem)⟩
  obtain_dep ⟨J, sch⟩ := schedule Z hw
  obtain_dep ⟨X, G, xa, g, gp, hits⟩ :=
    trace_realization Z enum onto hw fam rule pr it bg hd hv next bits hp sch rich
  obtain_dep ⟨f, L, cf, full', inj', val, bad⟩ := forced G g gp
  have mem {x y} : f x ∈ f y ↔ M.mem x y := image_member_l f inj' full'
  have none := ((fails_iff (preserves_zfc_l row.order Z g) _ _ _).mp bad).2
  apply none (f X) (mem.mpr xa)
  intro u hu v hv'
  obtain ⟨j, hj, rfl⟩ := (full' ω u).mp hu
  obtain ⟨i, hi, rfl⟩ := (full' ω v).mp hv'
  obtain_dep ⟨k, hk, idx⟩ := sch.1 j i hj hi
  obtain_dep ⟨r, gr, rs⟩ := hits k hk
  obtain_dep ⟨m, hm, im, mx, a, ca, ar⟩ := (rs.2 j i idx).1
  have read := table G g (g.upward p b gp row.base (row.top p hp)) f cf L val
  exact ⟨f m, mem.mpr hm, mem.mpr im, mem.mpr mx, f a, image_kpair_l f full' ca,
    (read a ((prod a).mpr ⟨j, hj, m, hm, ca⟩)).1.mpr ⟨r, gr, ar⟩⟩

end Mad

end InfinitaryCombinatorics.CountableSupport
