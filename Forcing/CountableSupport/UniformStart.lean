import InitialMaster
import UniformMoves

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

variable {ω A b δ F T γ D V H K p α B R : M.Domain}

/-- The initial state and all subsequent local transitions come
from a single hull. The extra seed can include the cofinal sequence. -/
theorem uniform_start {n} {φ : BinarySchema (n+4)} {ρ : Env M n}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (base : PBase_d pairs ω A)
    (rule : Row_rule_d pairs true ω φ ρ) (pr : Row_pr_rule_d pairs φ ρ)
    (it : Row_iteration_d pairs true ω b φ ρ δ F T)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V T)
    (ha : M.mem α γ) (hb : Entry_d M α B F) (hr : Entry_d M α R T)
    (bits : Bits M ω D V H K) (hp : M.mem p D)
    (stable : Stable Z ω A b F T γ D V H p α)
    {E} (small : M.CardinalLessOrEqual pairs E ω) :
    ∃ χ I N X m τ x, Hsub_d pairs ω χ I N ∧ M.MemberSubset E N ∧
      M.mem ω N ∧ M.mem F N ∧ M.mem T N ∧ M.mem b N ∧ M.mem α N ∧ M.mem p N ∧
      (∀ β, M.mem β N → Row_pil_stage_d pairs F T b N β) ∧
      M.mem X A ∧ UniformMoves Z ω A b F T γ D V H p α N X ∧
      KPair_d M x m τ ∧ Check_d M b p τ ∧ Row_pr_state_d pairs α B R b D N x ∧
      ∀ U, Generic_d M B R B U → U m →
        Miller.CheckedAt Z (fun _ C => PBase_d (pairing C)) ω A b B R U →
        Active M B D V U p ∧ Possible M ω B D V H p X U := by
  obtain_dep ⟨a, u, Y, ab, rest, ub, ua, ya, start⟩ :=
    start_below Z base it.1 hd hv ha hb hr hp stable
  obtain_dep ⟨t, v, pv, at'⟩ := triple_exists_l M Z.1 (KP.exists_pair kp) α p u
  obtain_dep ⟨E', ins⟩ := KP.exists_insert kp E t
  obtain_dep ⟨o, _, ho⟩ := hw.1.1
  obtain_dep ⟨χ, I, N, X, hull, inc, wn, _, _, fn, tn, bn, pil, xa, xy, _, moves⟩ :=
    uniform_moves Z enum onto hw base rule pr it hd hv bits hp stable
      (ZF.countable_insert_l pairs zf hw small ins) ya ho
  obtain ⟨an, vn⟩ := hull_coords Z hull (inc t ((ins t).mpr (.inr rfl))) at'
  obtain ⟨pn, un⟩ := hull_coords Z hull vn pv
  obtain_dep ⟨m, mu, master⟩ := master_below Z it.1 hb hr bn (pil α an) ub un
  have row := it.1.stages α B R hb hr
  have ma := row.order.trans m u a mu.1 ub ab mu.2.2 ua
  obtain_dep ⟨K', quot⟩ := row_quot_exists_l zf row.base α D N
  obtain_dep ⟨τ, check, name, _⟩ := zf_check_l M zf row.base p
  obtain_dep ⟨x, code⟩ := (pairs).total m τ
  have mem := row_quot_check_l zf row.order row.base quot hp pn ab rest check mu.1 ma
  refine ⟨χ, I, N, X, m, τ, x, hull, fun s h => inc s ((ins s).mpr (.inl h)), wn, fn, tn, bn,
    an, pn, pil, xa, moves, code, check, ⟨m, τ, K', code, master, name, quot, mem⟩,
    fun U gen gm kept => ?_⟩
  have ord := it.1.conditions.1.mem ((it.1.conditions.2.2 γ).mpr ⟨D, hd⟩)
  have link := it.1.links α γ B R D V hb hr hd hv (ord.transitive.memberSubset ha)
  refine ⟨(active_iff Z link gen hp ab rest).mpr (gen.upward m a gm ab ma), fun i hi => ?_⟩
  obtain_dep ⟨q, hq, qp, hit⟩ := start U gen (gen.upward m u gm ub mu.2.2) kept i hi
  exact ⟨q, hq, qp, fun z hz zx => hit z hz (xy z zx)⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
