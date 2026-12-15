import HullWitness

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

variable (M : Structure.{u}) in
set_predicate Request_d / request_m (B D V H p G L) in M :=
  ⟪∃ q ∈ D, accepted_sat_l(B, V, G, q) ∧ covers_sat_l(V, H, p, L, q)⟫

variable (M : Structure.{u}) in
set_predicate AnswerAt_d / answerAt_m (A B C S D V H J p G W n L z) in M :=
  ⟪∃ q ∈ D, ∃ u ∈ C, kpair_sat_l(z, q, u) ∧
    accepted_sat_l(B, V, G, q) ∧ covers_sat_l(V, H, p, L, q) ∧
    accepted_sat_l(B, S, G, u) ∧
    (∀ x ∈ C, entry_sat_l(q, x, V) → entry_sat_l(u, x, S)) ∧
    ∃ Y ∈ A, (∀ i ∈ W, ¬ i ∈ n → i ∈ Y) ∧
    ∃ t ∈ C, entry_sat_l(u, t, S) ∧ ∃ y, kpair_sat_l(y, q, Y) ∧ entry_sat_l(y, t, J)⟫

variable (M : Structure.{u}) in
set_predicate Fit_d / fit_m (ω A B C S D V H J p F G W) in M :=
  ⟪W ∈ A ∧ ∀ k ∈ ω, ∃ n ∈ ω, k ∈ n ∧ ∀ L ∈ F, L ⊆ n →
    request_sat_l(B, D, V, H, p, G, L) →
      ∃ z, answerAt_sat_l(A, B, C, S, D, V, H, J, p, G, W, n, L, z)⟫

variable {ω A B C S D V H J p F G Q T P : M.Domain}

/-- Diagonalize once, retaining all attainable requests at every
successful length, before knowing the ground diagonal member. -/
theorem fit_exists (hw : M.IsOmega ω) (base : PBase_d pairs ω A)
    (act : ∀ x, M.mem x Q ↔ M.mem x D ∧ Accepted_d M B V G x)
    (next : ∀ x, M.mem x P ↔ M.mem x C ∧ Accepted_d M B S G x)
    (rel : ∀ q Y, M.mem q D → M.mem Y A →
      Entry_d M q Y T → Ready_d M P C S V J q Y)
    {R} (seq : M.IsSetFunctionFromTo pairs R ω A)
    (fit : ∀ n W, Entry_d M n W R → Window_d M A Q V H p T n W) (F : M.Domain) :
    ∃ W, Fit_d M ω A B C S D V H J p F G W := by
  obtain_dep ⟨W, wa, diag⟩ := PPoint.level_diagonal Z hw base (PPoint.sequence_levels Z seq)
  refine ⟨W, wa, fun k hk => ?_⟩
  obtain_dep ⟨n, hn, kn, tail⟩ := diag k hk
  obtain_dep ⟨X, xa, nx⟩ := seq.2.2 n hn
  refine ⟨n, hn, kn, fun L _ sub hit => ?_⟩
  obtain_dep ⟨r, rd, acc, cover⟩ := hit
  obtain_dep ⟨q, hq, yes, Y, ya, qy, xy⟩ :=
    fit n X nx L sub ⟨r, (act r).mpr ⟨rd, acc⟩, cover⟩
  obtain ⟨qd, active⟩ := (act q).mp hq
  obtain_dep ⟨t, ht, u, hu, ut, bound, mark⟩ := rel q Y qd ya qy
  obtain_dep ⟨z, code⟩ := (pairs).total q u
  exact ⟨z, q, qd, u, ((next u).mp hu).1, code, active, yes, ((next u).mp hu).2, bound,
    Y, ya, fun i iw late => xy i (tail X xa nx i iw late), t, ((next t).mp ht).1, ut, mark⟩

end RowQuotient

end InfinitaryCombinatorics.CountableSupport
