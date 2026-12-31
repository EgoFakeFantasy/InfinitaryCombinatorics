import ContinuationWindows
import QuotientAdvance

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

open PPoint

variable {ω A α B R b β C S D V H K J p X : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U

/-- A single move advances past k and keeps all residual requests
for X available through every permitted generic containing u. -/
def Move (ω A b B C S D V H p X k : M.Domain) (U : M.Domain → Prop) : Prop :=
  ∃ n q u, M.mem n ω ∧ M.mem k n ∧ Active M B D V U q ∧ Entry_d M q p V ∧
    (∀ i, M.mem i n → M.mem i X → Entry_d M i q H) ∧
    Active M B C S U u ∧ (∀ x, M.mem x C → Entry_d M q x V → Entry_d M u x S) ∧
    ∀ G, Generic_d M C S C G → G u →
      Miller.CheckedAt Z (fun _ Y => PBase_d (pairing Y)) ω A b C S G →
      Active M C D V G q ∧ Possible M ω C D V H q X G

theorem move_of_diagonal (row : Row_stage_d M α B R b) (gen : Generic_d M B R B U)
    (e : M.Domain → (later).Domain)
    (full : ∀ a z, z ∈ e a ↔ ∃ x, M.mem x a ∧ e x = z) (inj : Function.Injective e)
    (ez : (later).Models ZFC) (bits : Bits M ω D V H K)
    {Q T L : (later).Domain}
    (act : ∀ z, z ∈ Q ↔ ∃ q, Active M B D V U q ∧ e q = z)
    (rel : ∀ q Y, Entry_d (later) (e q) (e Y) T ↔
      M.mem q D ∧ M.mem Y A ∧ Ready pairs B C S V J q Y U)
    (table : Continuations Z ω A C S b D V H J)
    (seq : (later).IsSetFunctionFromTo (pairing ez) L (e ω) (e A))
    (fit : ∀ n W, Entry_d (later) n W L → Window_d (later) (e A) Q (e V) (e H) (e p) T n W)
    (diag : Diagonal_d (later) (e ω) (e A) L (e X))
    (possible : Possible M ω B D V H p X U) {k} (hk : M.mem k ω) :
    Move Z ω A b B C S D V H p X k U := by
  obtain_dep ⟨n, q, Y, hn, kn, hq, qp, ya, qy, marks, keep⟩ :=
    advance Z row gen e full inj ez bits act seq fit diag possible hk
  obtain_dep ⟨u, hu, below, all⟩ := realize Z table hq.1 ya ((rel q Y).mp qy).2.2
  refine ⟨n, q, u, hn, kn, hq, qp, marks, hu, below, fun G g gu kept => ?_⟩
  obtain ⟨active, can⟩ := all G g gu kept
  exact ⟨active, keep C G q hq.1 (bits.refl q hq.1) can⟩

/-- For one prescribed pair of cuts, refine any possible Y to a
single ground X before k is specified. Iterating this with a fixed X
requires the master-model diagonal, rather than new choices of X. -/
theorem move_family (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (row : Row_stage_d M α B R b) (next : Row_stage_d M β C S b)
    (first : Row_link_d pairs α B R C S) (last : Row_link_d pairs β C S D V)
    (O : Cond_order_d M D V D) (gen : Generic_d M B R B U)
    (bits : Bits M ω D V H K)
    (kept : Miller.CheckedAt Z (fun _ Y => PBase_d (pairing Y)) ω A b B R U)
    (stable : ∀ G, Generic_d M C S C G →
      Miller.CheckedAt Z (fun _ Y => PBase_d (pairing Y)) ω A b C S G →
      ∀ q, Active M C D V G q → Entry_d M q p V →
        ∃ X, M.mem X A ∧ Possible M ω C D V H q X G)
    {Y} (ya : M.mem Y A) (can : Possible M ω B D V H p Y U) :
    ∃ X, M.mem X A ∧ M.MemberSubset X Y ∧
      ∀ k, M.mem k ω → Move Z ω A b B C S D V H p X k U := by
  obtain_dep ⟨ez, j, cj, base⟩ := kept
  obtain_dep ⟨s, gs⟩ := gen.inhabited
  have gb := gen.upward s b gs row.base (row.top s (gen.proper s gs).1)
  obtain_dep ⟨e, chk, full, inj⟩ := check_map_l row.order zf gen gb
  have eq : j = e := by
    funext x
    obtain_dep ⟨a, ca, _⟩ := zf_check_l M zf row.base x
    exact qval_unique_l (cj x a ca) (chk x a ca)
  subst j
  obtain_dep ⟨J, table⟩ := continuation_table Z next ω A D V H
  obtain_dep ⟨Q, act⟩ := carrier Z row gen e chk full inj D V
  obtain_dep ⟨T, rel⟩ := relation Z row gen e chk full inj C S D V J A
  obtain_dep ⟨L, seq, fit⟩ := next_windows Z enum onto hw row next first last O gen e full inj
    ez base act rel table stable
  have nat := image_omega_l (hEN := ez.1) e inj full zf (internal_foundation_l row.order zf gen)
    hw (fun W => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l ez)) W (e ω))
  obtain_dep ⟨W, diag⟩ := level_diagonal ez nat base (sequence_levels ez seq)
  have mem {x y} : e x ∈ e y ↔ M.mem x y := image_member_l e inj full
  obtain_dep ⟨o, _, ho⟩ := nat.1.1
  obtain_dep ⟨Z₀, za, zw, zy, _⟩ := base.2.2.1 W diag.1 (e Y) (mem.mpr ya) o ho
  obtain ⟨X, xa, rfl⟩ := (full A Z₀).mp za
  have sub : M.MemberSubset X Y := fun i hi => mem.mp (zy _ (mem.mpr hi))
  have diagX : Diagonal_d (later) (e ω) (e A) L (e X) := by
    refine ⟨za, fun i hi => ?_⟩
    obtain_dep ⟨n, hn, above, good⟩ := diag.2 i hi
    exact ⟨n, hn, above, fun Z' hz nz x hx => good Z' hz nz x (zw x hx)⟩
  have poss : Possible M ω B D V H p X U := by
    intro n hn
    obtain_dep ⟨q, hq, qp, hit⟩ := can n hn
    exact ⟨q, hq, qp, fun i hi ix => hit i hi (sub i ix)⟩
  exact ⟨X, xa, sub, fun _ hk =>
    move_of_diagonal Z row gen e full inj ez bits act rel table seq fit diagX poss hk⟩

end RowQuotient

end InfinitaryCombinatorics.CountableSupport
