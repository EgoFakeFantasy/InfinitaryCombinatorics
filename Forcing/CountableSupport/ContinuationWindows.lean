import ContinuationRelation
import QuotientCandidates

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
local_alias "later" => extension_l M zf B R B U

theorem transfer_ready (row : Row_stage_d M α B R b) (gen : Generic_d M B R B U)
    (e : M.Domain → (later).Domain)
    (full : ∀ a z, z ∈ e a ↔ ∃ x, M.mem x a ∧ e x = z) (inj : Function.Injective e)
    {P : (later).Domain} (act : ∀ z, z ∈ P ↔ ∃ q, Active M B C S U q ∧ e q = z)
    {X} : Ready_d (later) P (e C) (e S) (e V) (e J) (e p) (e X) ↔
      Ready pairs B C S V J p X U := by
  have ext := extension_ext_l row.order zf gen
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) ext
  have mem {x y} : e x ∈ e y ↔ M.mem x y := image_member_l e inj full
  constructor
  · rintro ⟨z, hz, r, hr, rz, below, y, pair, yz⟩
    obtain ⟨t, ht, rfl⟩ := (act z).mp hz
    obtain ⟨u, hu, rfl⟩ := (act r).mp hr
    obtain_dep ⟨a, code⟩ := (pairs).total p X
    have eq := kpair_unique_l (later) ext pair (image_kpair_l e full code)
    exact ⟨t, u, ht, hu, (edge u t S).mpr rz, fun x hx px =>
      (edge u x S).mpr (below _ (mem.mpr hx) ((edge p x V).mp px)),
      a, code, (edge a t J).mpr (eq ▸ yz)⟩
  rintro ⟨t, u, ht, hu, ut, below, y, pair, yt⟩
  refine ⟨e t, (act _).mpr ⟨t, ht, rfl⟩, e u, (act _).mpr ⟨u, hu, rfl⟩,
    (edge u t S).mp ut, ?_, e y, image_kpair_l e full pair, (edge y t J).mp yt⟩
  intro z hz pz
  obtain ⟨x, hx, rfl⟩ := (full C z).mp hz
  exact (edge u x S).mp (below x hx ((edge p x V).mpr pz))

/-- The actual relation of continuations is a set in the earlier
extension. Its definition only needs the ground table and quotient. -/
theorem relation (row : Row_stage_d M α B R b) (gen : Generic_d M B R B U)
    (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M B R B U s (e a))
    (full : ∀ a z, z ∈ e a ↔ ∃ x, M.mem x a ∧ e x = z) (inj : Function.Injective e)
    (C S D V J A : M.Domain) :
    ∃ T : (later).Domain, ∀ q X, Entry_d (later) (e q) (e X) T ↔
      M.mem q D ∧ M.mem X A ∧ Ready pairs B C S V J q X U := by
  obtain_dep ⟨P, act⟩ := carrier Z row gen e chk full inj C S
  have ez := preserves_zfc_l row.order Z gen
  have ze := ZFC.models_zf_l ez
  let η := (((((Definable.nilEnv P).push P).push (e C)).push (e S)).push (e V)).push (e J)
  let φ : BinarySchema 5 := {
    code := closedₛ ready_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨T, _, graph⟩ := name_rows_l (later) (ZF.modelsKP ze) (ZF.separates_l ze) φ η (e A) (e D)
  refine ⟨T, fun q X => (graph (e q) (e X)).trans ?_⟩
  have law : φ.denote η (e q) (e X) ↔ Ready_d (later) P (e C) (e S) (e V) (e J) (e q) (e X) :=
    readₛ ready_sat_l (later) ez.1 ((η.push (e q)).push (e X))
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  exact and_congr (image_member_l e inj full) (and_congr (image_member_l e inj full)
    (law.trans (transfer_ready Z row gen e full inj act)))

/-- Construct the sequence needed for candidate selection in the
prefix extension from stability at the next row. -/
theorem next_windows (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (row : Row_stage_d M α B R b) (next : Row_stage_d M β C S b)
    (first : Row_link_d pairs α B R C S) (last : Row_link_d pairs β C S D V)
    (O : Cond_order_d M D V D) (gen : Generic_d M B R B U)
    (e : M.Domain → (later).Domain)
    (full : ∀ a z, z ∈ e a ↔ ∃ x, M.mem x a ∧ e x = z) (inj : Function.Injective e)
    (ez : (later).Models ZFC) (base : PBase_d (pairing ez) (e ω) (e A))
    {Q T : (later).Domain}
    (act : ∀ z, z ∈ Q ↔ ∃ q, Active M B D V U q ∧ e q = z)
    (rel : ∀ q X, Entry_d (later) (e q) (e X) T ↔
      M.mem q D ∧ M.mem X A ∧ Ready pairs B C S V J q X U)
    (table : Continuations Z ω A C S b D V H J)
    (stable : ∀ G, Generic_d M C S C G →
      Miller.CheckedAt Z (fun _ Y => PBase_d (pairing Y)) ω A b C S G →
      ∀ q, Active M C D V G q → Entry_d M q p V →
        ∃ X, M.mem X A ∧ Possible M ω C D V H q X G) :
    ∃ L, (later).IsSetFunctionFromTo (pairing ez) L (e ω) (e A) ∧
      ∀ n W, Entry_d (later) n W L → Window_d (later) (e A) Q (e V) (e H) (e p) T n W := by
  have nat := image_omega_l (hEN := ez.1) e inj full zf (internal_foundation_l row.order zf gen)
    hw (fun W => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l ez)) W (e ω))
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) ez.1
  obtain_dep ⟨Y, ya, _⟩ := base.2.1 (e ω) (fun _ h => h)
  obtain ⟨W, wa, _⟩ := (full A Y).mp ya
  apply windows ez nat base _ (e H)
  intro z hz zp
  obtain ⟨q, hq, rfl⟩ := (act z).mp hz
  obtain_dep ⟨X, xa, good⟩ := ready Z enum onto row next first last O gen table ⟨W, wa⟩ hq
    (fun G g kept active => stable G g kept q active ((edge q p V).mpr zp))
  exact ⟨e X, (full A _).mpr ⟨X, xa, rfl⟩, (rel q X).mpr ⟨hq.1, xa, good⟩⟩

end RowQuotient

end InfinitaryCombinatorics.CountableSupport
