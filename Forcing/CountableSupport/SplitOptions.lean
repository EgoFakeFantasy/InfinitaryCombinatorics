import SplitSelectors
import HullWindows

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

variable {ω A α B R b β C S D V H K J p F W n L X χ I P N : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U

variable {q j : M.Domain}

include Z in
theorem choices_exist (B D V H q j ω G : M.Domain) :
    ∃ Y, Choices_d M B D V H q j ω G Y := by
  let η := (((((((Definable.nilEnv B).push B).push D).push V).push H).push q).push j).push G
  let φ : UnarySchema 7 := {
    code := closedₛ .existsE (option_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 1) (.bound 2) .newest) }
  obtain_dep ⟨Y, sep⟩ := ZF.separation_exists_d zf φ η ω
  refine ⟨Y, fun m => (sep m).trans (and_congr Iff.rfl ?_)⟩
  simp only [φ, schema_eval, Formula.satisfies_exists_iff, option_sat_l M Z.1]
  rfl

theorem option_iff (ext : Extensional (later))
    (e : M.Domain → (later).Domain)
    (full : ∀ a z, z ∈ e a ↔ ∃ x, M.mem x a ∧ e x = z) (inj : Function.Injective e)
    {G : (later).Domain} (filter : ∀ z, z ∈ G ↔ ∃ x, U x ∧ e x = z)
    (D V H q j m r : M.Domain) :
    Option_d (later) (e B) (e D) (e V) (e H) (e q) (e j) (e m) G (e r) ↔
      Active M B D V U r ∧ Entry_d M r q V ∧ RowHit_d M H j m r := by
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) ext
  have act := accepted_iff Z ext e full inj filter D V r
  constructor
  · rintro ⟨hd, acc, rq, a, code, ar⟩
    obtain_dep ⟨c, cc⟩ := (pairs).total j m
    have eq := kpair_unique_l (later) ext code (image_kpair_l e full cc)
    exact ⟨act.mp ⟨hd, acc⟩, (edge r q V).mpr rq, c, cc, (edge c r H).mpr (eq ▸ ar)⟩
  rintro ⟨hr, rq, c, cc, cr⟩
  exact ⟨(act.mpr hr).1, (act.mpr hr).2, (edge r q V).mp rq,
    e c, image_kpair_l e full cc, (edge c r H).mp cr⟩

theorem choices_infinite (row : Row_stage_d M α B R b) (O : Cond_order_d M D V D)
    (link : Row_link_d pairs α B R D V) (gen : Generic_d M B R B U)
    (e : M.Domain → (later).Domain)
    (full : ∀ a z, z ∈ e a ↔ ∃ x, M.mem x a ∧ e x = z) (inj : Function.Injective e)
    {G : (later).Domain} (filter : ∀ z, z ∈ G ↔ ∃ x, U x ∧ e x = z)
    (rich : RichRows M ω D V H p) (active : Active M B D V U q)
    (qp : Entry_d M q p V) (hp : M.mem p D) (hj : M.mem j ω)
    {Y} (choices : Choices_d (later) (e B) (e D) (e V) (e H) (e q) (e j) (e ω) G Y) :
    InfiniteReal_d (later) (e ω) Y := by
  refine ⟨fun m h => ((choices m).mp h).1, fun l hl => ?_⟩
  obtain ⟨i, hi, rfl⟩ := (full ω l).mp hl
  obtain_dep ⟨r, hr, rq, m, hm, im, mark⟩ := rich_active Z row O link gen rich active qp hp hj hi
  have law := option_iff Z (extension_ext_l row.order zf gen) e full inj filter D V H q j m r
  exact ⟨e m, (choices _).mpr ⟨(full ω _).mpr ⟨m, hm, rfl⟩, e r, law.mpr ⟨hr, rq, mark⟩⟩,
    (image_member_l e inj full).mpr im⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
