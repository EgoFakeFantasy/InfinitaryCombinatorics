import GuardedFusion
import IntervalInduction

/-! Induction for the splitting interval lemma in the ground model. -/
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
set_predicate GuardedStage_d / guardedStage_m (ρ:assign[0] F T b N w x γ) in M using I, hE, φ :=
  ⟪γ ∈ N → ∀ α B R D V, α ∈ N → α ⊆ γ →
    entry_sat_l(α,B,F) → entry_sat_l(α,R,T) → entry_sat_l(γ,D,F) → entry_sat_l(γ,V,T) →
    ∀ p τ K, Guarded_d(ρ,B,R,N,w,x,p) → row_quot_sat_l(α,B,b,D,N,K) →
      name_sat_l(B,τ) → mem_force_sat_l(B,R,B,p,τ,K) →
      ∃ q, Guarded_d(ρ,D,V,N,w,x,q) ∧ Formula.satisfies_isRestriction_iff(p,q,α) ∧
        row_quot_lower_sat_l(α,B,R,b,D,V,N,τ,p,q)⟫

theorem interval_iff (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (row : Row_stage_d M α B R b) (fin : Row_stage_d M γ D V b)
    (cw : Check_d M b ω w) (cx : Check_d M b X a) :
    MasterInterval Z (fun B R => Guarded_d (M := M) splitFormula (Definable.nilEnv b) B R N w a)
      α B R b D V N ↔ SplitInterval Z ω α B R b D V N X := by
  constructor
  · intro step m master keep τ K quot name hit
    obtain_dep ⟨s,g,rest,low⟩ :=
      step m τ K ((guarded_iff Z enum onto row cw cx).mpr ⟨master,keep⟩) quot name hit
    obtain ⟨ms,cut⟩ := (guarded_iff Z enum onto fin cw cx).mp g
    exact ⟨s,ms.1,rest,ms,low,cut⟩
  intro step m τ K g quot name hit
  obtain ⟨master,keep⟩ := (guarded_iff Z enum onto row cw cx).mp g
  obtain_dep ⟨s,_,rest,ms,low,cut⟩ := step m master keep τ K quot name hit
  exact ⟨s,(guarded_iff Z enum onto fin cw cx).mpr ⟨ms,cut⟩,rest,low⟩

def AdjacentSplit (ω b F T N X γ : M.Domain) : Prop :=
  ∀ α B R β C S, M.mem α N → M.mem β N → M.MemberSubset β γ → M.SuccessorOf β α →
    Entry_d M α B F → Entry_d M α R T → Entry_d M β C F → Entry_d M β S T →
      SplitInterval Z ω α B R b C S N X

/-- Only adjacent intervals need a forcing-specific proof. At every
limit the same table space and seed work for all the smaller rows. -/
theorem guarded_induction {n} {φ : BinarySchema (n+4)} {ρ : Env M n}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hull : Hsub_d pairs ω χ I N) (fn : M.mem F N) (tn : M.mem T N) (wn : M.mem ω N)
    (rule : Row_rule_d pairs true ω φ ρ) (it : Row_iteration_d pairs true ω b φ ρ δ F T)
    (gn : M.mem γ N) (hd : Entry_d M γ D F) (hv : Entry_d M γ V T)
    (prep : Prepared Z ω b F T N P D) (next : AdjacentSplit Z ω b F T N X γ)
    (an : M.mem α N) (ag : M.MemberSubset α γ) (hb : Entry_d M α B F) (hr : Entry_d M α R T) :
    SplitInterval Z ω α B R b D V N X := by
  have sys := it.1
  have fin := sys.stages γ D V hd hv
  obtain_dep ⟨w,cw,_⟩ := zf_check_l M zf fin.base ω
  obtain_dep ⟨a,cx,_⟩ := zf_check_l M zf fin.base X
  let test := fun B R => Guarded_d (M := M) splitFormula (Definable.nilEnv b) B R N w a
  let η := ((((((Definable.nilEnv b).push F).push T).push b).push N).push w).push a
  let ψ : UnarySchema 6 := {
    code := closedₛ[guardedStage_m_freeClosed splitFormula _ _ _ _ _ _ _ _
      split_closed (fun j => Fin.elim0 j) rfl rfl rfl rfl rfl rfl rfl]
      guardedStage_m splitFormula Fin.elim0
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have law i : ψ.denote η i ↔ MasterStage Z test F T b N i := by
    simp only [ψ,schema_eval]
    let ξ := η.push i
    refine (guardedStage_sat_l pairs Z.1 splitFormula ξ Fin.elim0
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest).trans ?_
    have eq : (⟨fun j => (Fin.elim0 j : Definitional.Term 7).eval ξ, ξ.free⟩ : Env M 0) =
        Definable.nilEnv b := by
      rw [Env.mk.injEq]
      exact ⟨funext (fun i => Fin.elim0 i),rfl⟩
    rw [eq]
    exact Iff.rfl
  have stage : MasterStage Z test F T b N γ := by
    apply interval_induction Z test (fun _ _ _ h => h.1.1) hull sys hd ψ η law
    · intro j U Y i C S nj ni ig succ hu hy hc hs
      exact (interval_iff Z enum onto (sys.stages j U Y hu hy) (sys.stages i C S hc hs) cw cx).mpr
        (next j U Y i C S nj ni ig succ hu hy hc hs)
    intro i C S lim ni ig hc hs ih j U Y nj ji hu hy
    apply (interval_iff Z enum onto (sys.stages j U Y hu hy) (sys.stages i C S hc hs) cw cx).mpr
    apply guarded_limit Z enum onto hull fn tn wn rule it lim ni hc hs prep
      (sys.links i γ C S D V hc hs hd hv ig).mem _ nj ji hu hy
    intro k L Q l A W nk nl li kl hl hq ha hW
    exact (interval_iff Z enum onto (sys.stages k L Q hl hq) (sys.stages l A W ha hW) cw cx).mp
      (ih l li nl k L Q A W nk kl hl hq ha hW)
  exact (interval_iff Z enum onto (sys.stages α B R hb hr) fin cw cx).mp
    (stage gn α B R D V an ag hb hr hd hv)

end RowQuotient
end InfinitaryCombinatorics.CountableSupport
