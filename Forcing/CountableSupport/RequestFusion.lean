import RequestAcceptance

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

variable {ω b δ F T γ D V A Q X N E : M.Domain}

/-- The support of the hull may be bounded strictly below the
terminal stage. In that case fusion takes place at the smaller
limit, while the requests are interpreted in the terminal forcing. -/
theorem thread_hits {γ₀ P S₀ F' T' q}
    (hw : M.IsOmega ω) (sys : Row_system_d pairs δ F T b)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V T)
    (hp : Entry_d M γ₀ P F) (ht' : Entry_d M γ₀ S₀ T)
    (sub : M.MemberSubset γ₀ γ)
    (hf : M.IsRestrictionOf pairs F' F γ₀) (ht : M.IsRestrictionOf pairs T' T γ₀)
    (limit : Row_limit_d pairs true ω γ₀ F' T' γ₀ P S₀)
    (cof : M.IsCofinalNondecreasingOrdinalSequence pairs A ω γ₀)
    (seq : M.IsSetFunctionFromTo pairs Q ω X)
    (states : ∀ i x, Entry_d M i x Q → Row_pr_thread_d pairs F T b D N A i x)
    (moves : ∀ i j x y, M.SuccessorOf j i → Entry_d M i x Q → Entry_d M j y Q →
      Row_pr_advance_d pairs F T b D V N A E i x y)
    (hq : M.mem q P)
    (pre : ∀ i x α p τ, Entry_d M i x Q → Entry_d M i α A → KPair_d M x p τ →
      M.IsRestrictionOf pairs p q α)
    (bound : ∀ r, M.mem r D → M.mem r N → Row_d M γ₀ r) :
    ∀ U, Generic_d M D V D U → U q → ∀ i, M.mem i ω →
      ∃ W r, Entry_d M i W E ∧ U r ∧ M.mem r W := by
  intro U gen gq i hi
  have link := sys.links γ₀ γ P S₀ D V hp ht' hd hv sub
  have fin := sys.stages γ D V hd hv
  have lim := cof.1
  obtain_dep ⟨j, succ, hj⟩ := hw.1.2 i hi
  obtain_dep ⟨x, _, ix⟩ := seq.2.2 i hi
  obtain_dep ⟨y, _, jy⟩ := seq.2.2 j hj
  obtain_dep ⟨l, α, B, R, β, C, S, W, step, ia, jb, hb, hr, hc, hs, iw,
    p, τ, s, σ, K, ν, η, _, sy, ps, name, quot, _, check, member, force, _, cut⟩ :=
    moves i j x y succ ix jy
  have eq := Z.1.eq_of_same_members l j (fun t => (step t).trans (succ t).symm)
  subst l
  have a := cof.isSetFunctionFromTo
  have ag := a.output_mem_of_pairMember ia
  have ab : M.MemberSubset α β := by
    rcases cof.isNondecreasing.2 i hi j hj succ.predecessor_mem α β ia jb with h | h
    · exact h ▸ fun _ h => h
    exact (lim.1.mem (a.output_mem_of_pairMember jb)).transitive.memberSubset h
  obtain ⟨pq, lower⟩ := row_pr_total_l zf hw sys hd hv hp ht' sub
    hf ht limit cof seq states moves hq pre bound
    ag hb hr name jy jb hs sy ab ps cut
  obtain_dep ⟨r, gr, rw⟩ := meets_request Z (sys.stages α B R hb hr) fin.order
    (sys.links α γ B R D V hb hr hd hv (fun z hz => sub z (lim.1.transitive α ag z hz)))
    name (link.mem q hq) pq quot member lower check force gen gq
  exact ⟨W, r, iw, gr, rw⟩

/-- The requests in E need not be dense or belong to the hull.
A coherent internal thread meeting them at successive cuts yields
one condition forcing the generic to meet every request. -/
theorem fuse_requests {n} {φ : BinarySchema (n+4)} {ρ : Env M n}
    (hw : M.IsOmega ω) (rule : Row_rule_d pairs true ω φ ρ)
    (it : Row_iteration_d pairs true ω b φ ρ δ F T)
    (lim : M.IsLimitOrdinal γ) (hd : Entry_d M γ D F) (hv : Entry_d M γ V T)
    (cof : M.IsCofinalNondecreasingOrdinalSequence pairs A ω γ)
    (seq : M.IsSetFunctionFromTo pairs Q ω X)
    (states : ∀ i x, Entry_d M i x Q → Row_pr_thread_d pairs F T b D N A i x)
    (moves : ∀ i j x y, M.SuccessorOf j i → Entry_d M i x Q → Entry_d M j y Q →
      Row_pr_advance_d pairs F T b D V N A E i x y) :
    ∃ q, M.mem q D ∧
      (∀ i x α p τ, Entry_d M i x Q → Entry_d M i α A → KPair_d M x p τ →
        M.IsRestrictionOf pairs p q α) ∧
      ∀ U, Generic_d M D V D U → U q → ∀ i, M.mem i ω →
        ∃ W r, Entry_d M i W E ∧ U r ∧ M.mem r W := by
  obtain_dep ⟨F', T', hf, ht, _, limit⟩ := row_iteration_limit_l zf hw rule it lim hd hv
  have sys := it.1
  have fin := sys.stages γ D V hd hv
  have sub := sys.conditions.1.transitive.memberSubset ((sys.conditions.2.2 γ).mpr ⟨D, hd⟩)
  obtain_dep ⟨q, hq, pre⟩ := row_pr_fuse_l Z hw sys sub hf ht it.2.1 limit cof seq states moves
  exact ⟨q, hq, pre, thread_hits Z hw sys hd hv hd hv (fun _ h => h) hf ht limit
    cof seq states moves hq pre (fun r h _ => fin.rows r h)⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
