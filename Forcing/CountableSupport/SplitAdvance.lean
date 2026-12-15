import SplitColours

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

open Miller
variable {q : M.Domain}

/-- Meet both colours with one quotient condition. After taking the
first witness, recompute the possible positions below it. Downward
closure of the decision table retains its first mark. -/
theorem split_advance (hull : Hsub_d pairs ω χ I N) (closed : PairClosed M P) (trans : M.TransitiveSet P)
    (row : Row_stage_d M α B R b) (O : Cond_order_d M D V D) (link : Row_link_d pairs α B R D V)
    (gen : Generic_d M B R B U) {s} (master : Mstr_d M B R B N s) (gs : U s)
    (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M B R B U s (e a))
    (full : ∀ a z, z ∈ e a ↔ ∃ x, M.mem x a ∧ e x = z) (inj : Function.Injective e)
    {G : (later).Domain} (filter : ∀ z, z ∈ G ↔ ∃ x, U x ∧ e x = z)
    (splits : ∀ Y, Ng_mem_d M B R B U N Y → InfiniteReal_d (later) (e ω) Y →
      Split_d (later) (e ω) Y (e X))
    {f g} (sel : Chooser Z setSchema P b f) (fn : M.mem f N)
    (pick : Chooser Z markSchema P b g) (gn : M.mem g N)
    (bn : Inside M P N B) (rn : Inside M P N R) (wn : Inside M P N ω)
    (dn : Inside M P N D) (vn : Inside M P N V) (hn : Inside M P N H)
    (trace : Traced M N b D) (rich : RichRows M ω D V H p) (hp : M.mem p D)
    {W} (bits : Bits M W D V H K) (active : Active M B D V U q)
    (qn : M.mem q N) (qp : Entry_d M q p V)
    (sch : Schedule M ω J) (k : M.Domain) :
    ∃ r, M.mem r N ∧ Active M B D V U r ∧ Entry_d M r q V ∧ SplitTask_d M ω H V p X J k r := by
  by_cases used : ∃ j i, Index_d M J j i k
  case neg =>
    exact ⟨q, qn, active, O.refl q active.1, qp, fun j i idx => (used ⟨j, i, idx⟩).elim⟩
  obtain_dep ⟨j, i, idx⟩ := used
  obtain ⟨hj, hi, unique⟩ := sch.2 j i k idx
  have colour {z} (hz : Active M B D V U z) (zn : M.mem z N) (zp : Entry_d M z p V) :=
    hull_colours Z hull closed trans row O link gen master gs e chk full inj filter splits
      sel fn pick gn bn rn wn dn vn hn trace rich hp hz zn zp hj hi
  obtain_dep ⟨m, hm, im, mx, r, rN, hr, rq, a, pair, ar⟩ := (colour active qn qp).1
  have rp := O.trans r q p hr.1 active.1 hp rq qp
  obtain_dep ⟨n, nw, ni, nx, t, tn, ht, tr, mark⟩ := (colour hr rN rp).2
  refine ⟨t, tn, ht, O.trans t r q ht.1 hr.1 active.1 tr rq,
    O.trans t r p ht.1 hr.1 hp tr rp, fun j' i' idx' => ?_⟩
  obtain ⟨rfl, rfl⟩ := unique j' i' idx'
  exact ⟨⟨m, hm, im, mx, a, pair, (bits.down r t hr.1 ht.1 tr a).1 ar⟩,
    n, nw, ni, nx, mark⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
