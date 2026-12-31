import SplitOptions
import HullDecode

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

variable {q j i : M.Domain}

/-- Find witnesses of either colour in the original hull. We first
select the entire set of possible positions in N[G], then select an
active condition after the colour has been chosen. -/
theorem hull_colours (hull : Hsub_d pairs ω χ I N) (closed : PairClosed M P) (trans : M.TransitiveSet P)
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
    (active : Active M B D V U q) (qn : M.mem q N) (qp : Entry_d M q p V)
    (hj : M.mem j ω) (hi : M.mem i ω) :
    (∃ m, M.mem m ω ∧ M.mem i m ∧ M.mem m X ∧ ∃ r, M.mem r N ∧
      Active M B D V U r ∧ Entry_d M r q V ∧ RowHit_d M H j m r) ∧
    (∃ m, M.mem m ω ∧ M.mem i m ∧ ¬ M.mem m X ∧ ∃ r, M.mem r N ∧
      Active M B D V U r ∧ Entry_d M r q V ∧ RowHit_d M H j m r) := by
  have ez := preserves_zfc_l row.order Z gen
  have mem {x y} : e x ∈ e y ↔ M.mem x y := image_member_l e inj full
  have nat m (hm : M.mem m ω) : Inside M P N m :=
    ⟨trans ω wn.1 m hm, hull_nat Z hull wn.2 m hm⟩
  have key {x} (hx : Inside M P N x) := options_key Z e full hull closed bn dn vn hn
    (show Inside M P N q from ⟨trans D dn.1 q active.1, qn⟩) (nat j hj) hx
  obtain_dep ⟨a, ha, ca⟩ := key wn
  obtain_dep ⟨Y, yn, choices⟩ := hull_witness Z hull closed sel fn row gen bn rn ha e chk filter _
    (set_law ez.1 ca G) (choices_exist ez (e B) (e D) (e V) (e H) (e q) (e j) (e ω) G)
  have big := choices_infinite Z row O link gen e full inj filter rich active qp hp hj choices
  have choose (m : M.Domain) (hm : M.mem m ω) (hy : e m ∈ Y) :
      ∃ r, M.mem r N ∧ Active M B D V U r ∧ Entry_d M r q V ∧ RowHit_d M H j m r := by
    obtain_dep ⟨t, ht, ct⟩ := key (nat m hm)
    obtain_dep ⟨z, zn, ok⟩ := hull_witness Z hull closed pick gn row gen bn rn ht e chk filter _
      (mark_law ez.1 ct G) (((choices (e m)).mp hy).2)
    obtain ⟨r, rd, rfl⟩ := (full D z).mp ok.1
    exact ⟨r, traced_mem Z hull row bn.2 rn.2 trace gen master gs e chk full inj rd zn,
      (option_iff Z ez.1 e full inj filter D V H q j m r).mp ok⟩
  obtain_dep ⟨⟨a, ay, ia, ax⟩, c, cy, ic, cx⟩ := splits Y yn big _ (mem.mpr hi)
  obtain ⟨m, hm, rfl⟩ := (full ω a).mp (big.1 a ay)
  obtain ⟨n, hn', rfl⟩ := (full ω c).mp (big.1 c cy)
  exact ⟨⟨m, hm, mem.mp ia, mem.mp ax, choose m hm ay⟩,
    n, hn', mem.mp ic, fun h => cx (mem.mpr h), choose n hn' cy⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
