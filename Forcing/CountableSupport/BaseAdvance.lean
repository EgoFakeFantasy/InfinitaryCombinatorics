import BaseRefine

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

variable {ω A b γ D V H K p N X χ I α B R β C S J L k E : M.Domain}

theorem advance_base_state (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hull : Hsub_d pairs ω χ I N) (bn : M.mem β N) (bg : M.mem β γ) (ab : M.MemberSubset α β)
    (row : Row_stage_d M α B R b) (next : Row_stage_d M β C S b) (O : Cond_order_d M D V D)
    (first : Row_link_d pairs α B R C S) (last : Row_link_d pairs β C S D V)
    (closed : SpliceClosed M γ D N) (bits : Bits M ω D V H K)
    (table : Continuations Z ω A B R b D V H J) (table' : Continuations Z ω A C S b D V H L)
    (xa : M.mem X A) (hp : M.mem p D) (pil : Row_pil_d pairs α B R b C S N)
    (before : ∀ G, Generic_d M B R B G →
      Miller.CheckedAt Z (fun _ Y => PBase_d (pairing Y)) ω A b B R G)
    (req : ∀ r, M.mem r E ↔ M.mem r D ∧ InitialBits_d M V H p X k r)
    (moves : ∀ m, Mstr_d M B R B N m → ∀ U, Generic_d M B R B U → U m →
      Miller.CheckedAt Z (fun _ Y => PBase_d (pairing Y)) ω A b B R U →
      ∀ q, M.mem q N → M.mem q D → Entry_d M q p V → Possible M ω B D V H q X U →
        HullMove Z ω A b B C S D V H N q X k U)
    {y} (state : Row_pr_state_d pairs α B R b D N y)
    (extra : BaseState_d M B R b V J p X y) :
    ∃ z, Row_pr_state_d pairs β C S b D N z ∧
      BaseState_d M C S b V L p X z ∧ Row_pr_move_d pairs α B R b D V N β S E y z := by
  obtain_dep ⟨m, τ, Q, code, master, name, quot, hit⟩ := state
  obtain_dep ⟨m', τ', W, η, key, sub, check, forced⟩ := extra
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M code key
  obtain_dep ⟨Y, cut⟩ := commit_request Z C S V L X E
  obtain_dep ⟨z, s, σ, a, h, move, pair, _, ca, member⟩ :=
    advance_quotient Z enum onto hull bn ab row next.order O first last code master quot name hit
      (E := Y) (by
        rintro U gen gm q qn active ⟨e, chk, full, inj, val⟩
        have qw := (image_member_l e inj full).mp
          ((qval_mem_forcing_l row.order zf gen val (chk W η check)).mp ⟨m, gm, forced⟩)
        obtain ⟨qp, live⟩ := sub q qw
        have kept := before U gen
        have can := possible_of_live Z row table gen gm kept active xa live
        obtain_dep ⟨r, rn, hr, task, ready⟩ :=
          commit_move Z enum onto hull.1 next first last (row_link_comp_l zf O ab first last)
            gen bg bn closed bits table' active.1 xa (moves m master U gen gm kept q qn active.1 qp can)
        exact ⟨r, rn, hr, task.1, (cut r).mpr ⟨(req r).mpr
          ⟨hr.1, O.trans r q p hr.1 active.1 hp task.1 qp, task.2⟩, ready⟩⟩)
      (fun _ => True) (by
        intro ρ Q' q' n' h'
        obtain_dep ⟨s, sc, ms, master', low⟩ := pil ρ m Q' q' n' h' master
        exact ⟨s, sc, ms, master', low, trivial⟩)
  refine ⟨z, h, ⟨s, σ, Y, a, pair, ?_, ca, member⟩,
    move_subset Z row.base (fun r hr => ((cut r).mp hr).1) move⟩
  intro r hr
  obtain ⟨re, ready⟩ := (cut r).mp hr
  exact ⟨((req r).mp re).2.1, ready s member.1⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
