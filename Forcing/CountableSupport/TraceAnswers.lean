import TraceApproximation

/-! Witness closure for a terminal binary relation on reals. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RowTrace

variable {ω w κ γ b δ α β F K D V L B R C G P A i j x y Y X H T q a p c k r E S n W J U I : M.Domain}

section
variable (M : Structure.{u})

/-- Close both under membership and under finding a witness to a
specified binary relation on reals. The latter is needed for density. -/
set_predicate Answer_d / answer_m (w F C G T A Q i X β) in M :=
  ⟪(entry_sat_l(i,X,A) → marked_sat_l(w,F,C,G,T,i,X,β)) ∧
    ((∃ Y, Y ⊆ w ∧ entry_sat_l(i,Y,A) ∧ entry_sat_l(X,Y,Q)) →
     ∃ Y, marked_sat_l(w,F,C,G,T,i,Y,β) ∧ entry_sat_l(X,Y,Q))⟫

set_predicate Request_d / request_m (w F C G T A Q z β) in M :=
  ⟪∃ i X, kpair_sat_l(z,i,X) ∧ answer_sat_l(w,F,C,G,T,A,Q,i,X,β)⟫
end

variable {Q : M.Domain}

theorem answer_later (approx : Approximates M w κ γ F C G T A)
    (lt : M.mem α β) (ht : M.mem β γ) (ok : Answer_d M w F C G T A Q i X α) :
    Answer_d M w F C G T A Q i X β := by
  refine ⟨fun h => approx.2 α β lt ht i X (ok.1 h),?_⟩
  intro h
  obtain_dep ⟨Y,seen,response⟩ := ok.2 h
  exact ⟨Y,approx.2 α β lt ht i Y seen,response⟩

include Z in
theorem answer_at (lim : M.IsLimitOrdinal γ)
    (approx : Approximates M w κ γ F C G T A) (hi : M.mem i κ)
    (sub : M.MemberSubset X w) (Q : M.Domain) :
    ∃ β, M.mem β γ ∧ Answer_d M w F C G T A Q i X β := by
  have first : ∃ α, M.mem α γ ∧ (Entry_d M i X A → Marked_d M w F C G T i X α) := by
    by_cases hit : Entry_d M i X A
    · obtain_dep ⟨α,ha,mark⟩ := (approx.1 i hi X).mp ⟨sub,hit⟩
      exact ⟨α,ha,fun _ => mark⟩
    obtain_dep ⟨α,ha⟩ := lim.2.1
    exact ⟨α,ha,fun h => (hit h).elim⟩
  obtain_dep ⟨α,ha,fst⟩ := first
  by_cases need : ∃ Y, M.MemberSubset Y w ∧ Entry_d M i Y A ∧ Entry_d M X Y Q
  · obtain_dep ⟨Y,sy,hit,edge⟩ := need
    obtain_dep ⟨β,hb,mark⟩ := (approx.1 i hi Y).mp ⟨sy,hit⟩
    rcases lim.1.wellOrder.linear.compare α ha β hb with eq | lt | gt
    · have same := Z.1.eq_of_same_members α β eq
      subst β
      exact ⟨α,ha,fst,fun _ => ⟨Y,mark,edge⟩⟩
    · exact ⟨β,hb,(fun h => approx.2 α β lt hb i X (fst h)),fun _ => ⟨Y,mark,edge⟩⟩
    exact ⟨α,ha,fst,fun _ => ⟨Y,approx.2 β α gt ha i Y mark,edge⟩⟩
  exact ⟨α,ha,fst,fun h => (need h).elim⟩

end RowTrace
end InfinitaryCombinatorics.CountableSupport
