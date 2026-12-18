import GuardedAdvance
import EnrichedThread

/-! Internal indexed choice with the splitting invariant. -/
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

variable {ω α β γ δ b B R C S D V A T P H K J Q L χ I N X Y W F E v w p q r s t
  a i j k n m f g h d u' y z : M.Domain}
variable {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U

variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M) (φ : Formula 1 3) in
set_predicate GuardedState_d / guardedState_m (ρ:assign[0] F T b D N A w x i y) in M using I, hE, φ :=
  ⟪∃ α B R m τ, entry_sat_l(i,α,A) ∧ entry_sat_l(α,B,F) ∧ entry_sat_l(α,R,T) ∧
    row_pr_state_sat_l(α,B,R,b,D,N,y) ∧ kpair_sat_l(y,m,τ) ∧ Guarded_d(ρ,B,R,N,w,x,m)⟫

theorem guarded_thread (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hull : Hsub_d pairs ω χ I N) (fn : M.mem F N) (tn : M.mem T N) (gn : M.mem γ N)
    (sys : Row_system_d pairs δ F T b) (hd : Entry_d M γ D F) (hv : Entry_d M γ V T)
    (prep : Prepared Z ω b F T N P L) (earlier : SplitIntervals Z ω b F T γ N X)
    (cw : Check_d M b ω w) (cx : Check_d M b X a)
    {γ₀} (cof : M.IsCofinalNondecreasingOrdinalSequence pairs A ω γ₀)
    (idx : ∀ i a, Entry_d M i a A → M.mem a N ∧ M.mem a γ)
    (seq : M.IsSetFunctionFromTo pairs E ω W)
    (tasks : ∀ i Y, Entry_d M i Y E → SplitDemand M ω b D V N P X Y)
    {x₀} (init : GuardedState_d pairs splitFormula (Definable.nilEnv b) F T b D N A w a b x₀) :
    ∃ X Q, M.IsSetFunctionFromTo pairs Q ω X ∧ Entry_d M b x₀ Q ∧
      (∀ i x, Entry_d M i x Q → Row_pr_thread_d pairs F T b D N A i x) ∧
      ∀ i j x y, M.SuccessorOf j i → Entry_d M i x Q → Entry_d M j y Q →
        Row_pr_advance_d pairs F T b D V N A E i x y := by
  let η := ((Definable.nilEnv b).push a).push w
  let φ : BinarySchema (2+8) := {
    code := closedₛ[guardedState_m_freeClosed splitFormula _ _ _ _ _ _ _ _ _ _ _
      split_closed (fun i => Fin.elim0 i) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
      guardedState_m splitFormula Fin.elim0
      (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 7) (.bound 8)
      (.bound 10) (.bound 11) (.bound 1) .newest }
  have law i y : φ.denote (requestEnv η F T b D V N A E) i y ↔
      GuardedState_d pairs splitFormula (Definable.nilEnv b) F T b D N A w a i y := by
    simp only [φ,schema_eval]
    let ξ := ((requestEnv η F T b D V N A E).push i).push y
    refine (guardedState_sat_l pairs Z.1 splitFormula ξ Fin.elim0
      (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 7) (.bound 8)
      (.bound 10) (.bound 11) (.bound 1) .newest).trans ?_
    have eq : (⟨fun j => (Fin.elim0 j : Definitional.Term 12).eval ξ, ξ.free⟩ : Env M 0) =
        Definable.nilEnv b := by
      rw [Env.mk.injEq]
      exact ⟨funext (fun i => Fin.elim0 i),rfl⟩
    rw [eq]
    exact Iff.rfl
  apply run_enriched Z hull.1 sys hd hv cof idx seq
    (fun B R => Guarded_d (M := M) splitFormula (Definable.nilEnv b) B R N w a) η φ law _ init
  intro i Y α B R β C S y m τ an bn lt ab hb hr hc hs first last iy st key good
  have O := (sys.stages γ D V hd hv).order
  have link := row_link_comp_l zf O ab first last
  exact advance_guard Z enum onto hull
    (hull_lookup Z hull sys.conditions.2.1 fn an hb) (hull_lookup Z hull sys.relations.2.1 tn an hr)
    (hull_lookup Z hull sys.conditions.2.1 fn gn hd) (hull_lookup Z hull sys.relations.2.1 tn gn hv)
    bn ab (sys.stages α B R hb hr) (sys.stages β C S hc hs) O first last
    (earlier α B R β C S an bn lt ab hb hr hc hs) (prep.2 α B R γ D V an gn hb hr hd hv link)
    (tasks i Y iy) st key cw cx good

end RowQuotient
end InfinitaryCombinatorics.CountableSupport
