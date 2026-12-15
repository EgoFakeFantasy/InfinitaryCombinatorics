import SplitInvariant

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

variable {ω α B R b β C S D V N X H J p E x w χ I : M.Domain}

/-- The interval property needed for the new master. At the left
endpoint the old master already preserves splitting over N. -/
def SplitInterval (ω α B R b C S N X : M.Domain) : Prop :=
  ∀ m, Mstr_d M B R B N m → SplitMaster Z ω b B R N X m →
    ∀ ρ K, Row_quot_d pairs α B b C N K → Name_d M B ρ → Mem_force_d M B R B m ρ K →
      ∃ s, M.mem s C ∧ M.IsRestrictionOf pairs m s α ∧ Mstr_d M C S C N s ∧
        Row_quot_lower_d pairs α B R b C S N ρ m s ∧ SplitMaster Z ω b C S N X s

theorem advance_split_state (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hull : Hsub_d pairs ω χ I N) (bn : M.mem β N) (ab : M.MemberSubset α β)
    (row : Row_stage_d M α B R b) (next : Row_stage_d M β C S b) (O : Cond_order_d M D V D)
    (first : Row_link_d pairs α B R C S) (last : Row_link_d pairs β C S D V)
    (cw : Check_d M b ω w) (cx : Check_d M b X x)
    (interval : SplitInterval Z ω α B R b C S N X)
    {k} (req : ∀ r, M.mem r E ↔ M.mem r D ∧ SplitTask_d M ω H V p X J k r)
    (moves : ∀ m, Mstr_d M B R B N m → ∀ U, Generic_d M B R B U → U m →
      SplitsLift Z ω b B R N X U →
      ∀ q, Active M B D V U q → M.mem q N → Entry_d M q p V → ∀ k,
        ∃ r, M.mem r N ∧ Active M B D V U r ∧ Entry_d M r q V ∧ SplitTask_d M ω H V p X J k r)
    {y} (state : Row_pr_state_d pairs α B R b D N y)
    (extra : SplitState_d (n := 0) splitFormula (Definable.nilEnv b) B R b V N p w x y) :
    ∃ z, Row_pr_state_d pairs β C S b D N z ∧
      SplitState_d (n := 0) splitFormula (Definable.nilEnv b) C S b V N p w x z ∧
      Row_pr_move_d pairs α B R b D V N β S E y z := by
  obtain_dep ⟨m, τ, K, code, master, name, quot, hit⟩ := state
  obtain_dep ⟨kept, W, η, sub, check, forced⟩ :=
    (split_state_iff Z enum onto row master.1 code cw cx _).mp extra
  obtain_dep ⟨z, s, σ, a, h, move, key, good, ca, member⟩ :=
    advance_quotient Z enum onto hull bn ab row next.order O first last code master quot name hit
      (E := E) (by
        rintro U gen gm q qn active ⟨e, chk, full, inj, val⟩
        have qw := (image_member_l e inj full).mp
          ((qval_mem_forcing_l row.order zf gen val (chk W η check)).mp ⟨m, gm, forced⟩)
        obtain_dep ⟨r, rn, hr, rq, task⟩ :=
          moves m master U gen gm (kept U gen gm) q active qn (sub q qw) k
        exact ⟨r, rn, hr, rq, (req r).mpr ⟨hr.1, task⟩⟩)
      (SplitMaster Z ω b C S N X) (interval m master kept)
  exact ⟨z, h, (split_state_iff Z enum onto next member.1 key cw cx _).mpr
    ⟨good, E, a, fun r hr => ((req r).mp hr).2.1, ca, member⟩, move⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
