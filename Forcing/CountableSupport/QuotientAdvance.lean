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

open PPoint

variable {ω A Q V H K p T X L : M.Domain}

/-- The same candidate covers all of the requested initial segment
and has a continuation set covering the complementary tail. -/
theorem choose_candidate (seq : M.IsSetFunctionFromTo pairs L ω A)
    (fit : ∀ n W, Entry_d M n W L → Window_d M A Q V H p T n W)
    (diag : Diagonal_d M ω A L X) (possible : Possible_d M ω Q V H p X)
    {k} (hk : M.mem k ω) :
    ∃ n q C, M.mem n ω ∧ M.mem k n ∧ M.mem q Q ∧ Entry_d M q p V ∧
      M.mem C A ∧ Entry_d M q C T ∧ (∀ i, M.mem i n → M.mem i X → Entry_d M i q H) ∧
      ∀ i, M.mem i X → ¬ M.mem i n → M.mem i C := by
  obtain_dep ⟨n, hn, kn, tail⟩ := diag.2 k hk
  obtain_dep ⟨W, wa, nw⟩ := seq.2.2 n hn
  obtain_dep ⟨U, cap⟩ := KP.intersection_exists_d kp n X
  obtain_dep ⟨r, hr, rp, marks⟩ := possible n hn
  obtain_dep ⟨q, hq, cover, C, ca, qc, wc⟩ := fit n W nw U
    (fun i h => ((cap i).mp h).1) ⟨r, hr, rp, fun i h =>
      marks i ((cap i).mp h).1 ((cap i).mp h).2⟩
  exact ⟨n, q, C, hn, kn, hq, cover.1, ca, qc,
    fun i hi ix => cover.2 i ((cap i).mpr ⟨hi, ix⟩),
    fun i ix late => wc i (tail W wa nw i ix late)⟩

theorem Bits.flip (bits : Bits M ω Q V H K) : Bits M ω Q V K H :=
  ⟨bits.refl, bits.trans, fun p q hp hq qp x => (bits.down p q hp hq qp x).symm,
    fun q hq x no yes => bits.disjoint q hq x yes no, fun p hp x hx => by
      obtain_dep ⟨q, hq, qp, either⟩ := bits.decide p hp x hx
      exact ⟨q, hq, qp, either.symm⟩⟩

/-- The finite decisions survive all further refinements. Thus the
transition to a new quotient needs a witness for the tail only. -/
theorem retain {B D q n C} {U : M.Domain → Prop}
    (bits : Bits M ω D V H K) (hq : M.mem q D)
    (marks : ∀ i, M.mem i n → M.mem i X → Entry_d M i q H)
    (tail : ∀ i, M.mem i X → ¬ M.mem i n → M.mem i C)
    {r} (hr : M.mem r D) (rq : Entry_d M r q V)
    (next : Possible M ω B D V H r C U) :
    Possible M ω B D V H r X U := by
  intro m hm
  obtain_dep ⟨s, active, sr, hit⟩ := next m hm
  refine ⟨s, active, sr, fun i hi ix => ?_⟩
  by_cases early : M.mem i n
  · exact (bits.down q s hq active.1 (bits.trans s r q active.1 hr hq sr rq) i).1
      (marks i early ix)
  exact hit i hi (tail i ix early)

variable {α B R b D : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U

/-- Transfer the diagonal selection back to actual conditions. Once a
later quotient realizes the continuation request, it still realizes all
finite requests for the original X. The cut and generic can vary. -/
theorem advance (row : Row_stage_d M α B R b) (gen : Generic_d M B R B U)
    (e : M.Domain → (later).Domain)
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    (ez : (later).Models ZFC) (bits : Bits M ω D V H K)
    {Q L T : (later).Domain}
    (active : ∀ y, y ∈ Q ↔ ∃ q, Active M B D V U q ∧ e q = y)
    (seq : (later).IsSetFunctionFromTo (pairing ez) L (e ω) (e A))
    (fit : ∀ n W, Entry_d (later) n W L → Window_d (later) (e A) Q (e V) (e H) (e p) T n W)
    (diag : Diagonal_d (later) (e ω) (e A) L (e X))
    (possible : Possible M ω B D V H p X U) {k} (hk : M.mem k ω) :
    ∃ n q C, M.mem n ω ∧ M.mem k n ∧ Active M B D V U q ∧ Entry_d M q p V ∧
      M.mem C A ∧ Entry_d (later) (e q) (e C) T ∧
      (∀ i, M.mem i n → M.mem i X → Entry_d M i q H) ∧
      ∀ B' G r, M.mem r D → Entry_d M r q V →
        Possible M ω B' D V H r C G → Possible M ω B' D V H r X G := by
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) ez.1
  have mem {x y} : e x ∈ e y ↔ M.mem x y := image_member_l e inj full
  obtain_dep ⟨m, y, W, hm, km, hy, yp, wa, yw, marks, tail⟩ :=
    choose_candidate ez seq fit diag ((reflect_possible Z row gen e full inj active).mpr possible)
      (mem.mpr hk)
  obtain ⟨n, hn, rfl⟩ := (full ω m).mp hm
  obtain ⟨q, hq, rfl⟩ := (active y).mp hy
  obtain ⟨C, ca, rfl⟩ := (full A W).mp wa
  have hit i hi ix := (edge i q H).mpr (marks _ (mem.mpr hi) (mem.mpr ix))
  exact ⟨n, q, C, hn, mem.mp km, hq, (edge q p V).mpr yp, ca, yw, hit, fun _ _ _ hr rq =>
    retain bits hq.1 hit (fun i ix late => mem.mp (tail _ (mem.mpr ix) (fun h => late (mem.mp h)))) hr rq⟩

end RowQuotient

end InfinitaryCombinatorics.CountableSupport
