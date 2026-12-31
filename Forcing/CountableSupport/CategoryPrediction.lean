import CategoryEnvelope
import LocalPrefixes
import CategoryMoves

/-! Reading a guide from a single real that agrees with its prefix codes infinitely often. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BaireCategory
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}

open WidthCoding
section
variable (M : Structure.{u})

set_predicate Prediction_d / prediction_m (w J E g q n k j) in M :=
  ⟪j ∈ w ∧ move_sat_l(J,k,j) ∧
    (∃ x, entry_sat_l(k,x,g) ∧ (Formula.satisfies_extensionalEq_iff_eq(j,x) ∨ j ∈ x)) ∧
    ∃ y, entry_sat_l(n,y,q) ∧ WidthCoding.readsDigit_sat_l(E,k,j,y)⟫

set_predicate Play_d / play_m (w J E f g q n k j) in M :=
  ⟪Prediction_d(w,J,E,g,q,n,k,j) ∨
    (¬ (∃ r, Prediction_d(w,J,E,g,q,n,k,r)) ∧ entry_sat_l(k,j,f))⟫
end

structure Run (I : kpair_convention_l.Interpretation M) (w J E K g q F : M.Domain) : Prop where
  fn : M.IsSetFunctionFromTo I F w w
  inside : ∀ n k, Entry_d M n k F → M.MemberSubset n k ∧ ∀ x, Entry_d M n x K → M.mem k x
  move : ∀ n m k j, M.SuccessorOf m n → Entry_d M n k F → Entry_d M m j F → Move_d M J k j
  follow : ∀ n m k j, M.SuccessorOf m n → Entry_d M n k F → Entry_d M m j F →
    ∀ r, Prediction_d M w J E g q n k r → j = r

/-- Internal runs for a definable prediction rule. Both the fixed
eventual bound and the varying trial bound use this recursion. -/
structure Motion (I : kpair_convention_l.Interpretation M) (w J K F : M.Domain)
    (accept : M.Domain → M.Domain → M.Domain → Prop) : Prop where
  fn : M.IsSetFunctionFromTo I F w w
  inside : ∀ n k, Entry_d M n k F → M.MemberSubset n k ∧ ∀ x, Entry_d M n x K → M.mem k x
  move : ∀ n m k j, M.SuccessorOf m n → Entry_d M n k F → Entry_d M m j F → Move_d M J k j
  follow : ∀ n m k j, M.SuccessorOf m n → Entry_d M n k F → Entry_d M m j F →
    ∀ r, accept n k r → j = r

theoremₛ play_bounded (hw : M.IsOmega w) (code : Codes pairs w E)
    (env : Envelope pairs w f g K) (ff : M.IsSetFunctionFromTo pairs f w w)
    (defaultMove : ∀ k j, Entry_d M k j f → Move_d M J k j)
    (fq : M.IsSetFunctionFromTo pairs q w w)
    {l} (φ : UnarySchema (l+2)) (ρ : Env M l)
    (accept : M.Domain → M.Domain → M.Domain → Prop)
    (rel : ∀ n k j, φ.denote ((ρ.push n).push k) j ↔
      accept n k j ∨ (¬ (∃ r, accept n k r) ∧ Entry_d M k j f))
    (sound : ∀ n k j, accept n k j → M.mem j w ∧ Move_d M J k j ∧
      ∃ y, Entry_d M n y q ∧ ReadsDigit_d M E k j y)
    (safe : ∀ n m k j x y, M.SuccessorOf m n → Entry_d M n x K → Entry_d M m y K →
      M.mem k x → accept n k j → M.mem j y) :
    ∃ F, Motion pairs w J K F accept := by
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtain_dep ⟨F,fn,init,next⟩ := ZFC.indexed_choice_l pairs Z φ ρ hw ho (by
    intro n k _ hk
    by_cases yes : ∃ j, accept n k j
    · obtain_dep ⟨j,hj⟩ := yes
      exact ⟨j,(sound _ _ _ hj).1,(rel n k j).mpr (.inl hj)⟩
    obtain_dep ⟨j,hj,kj⟩ := ff.2.2 k hk
    exact ⟨j,hj,(rel n k j).mpr (.inr ⟨yes,kj⟩)⟩)
  have step n m k j nm nk mj := (rel n k j).mp (next n m k j nm nk mj)
  have move (n m k j : M.Domain) (nm : M.SuccessorOf m n) (nk : Entry_d M n k F)
      (mj : Entry_d M m j F) : Move_d M J k j := by
    rcases step n m k j nm nk mj with hit | old
    · exact (sound _ _ _ hit).2.1
    exact defaultMove k j old.2
  have start u (hu : ∀ i, ¬ M.mem i u) : Entry_d M u u F := by
    have eq := Z.1.eq_of_same_members o u (fun i => iff_of_false (empty i) (hu i))
    exact eq ▸ init o empty
  refine ⟨F,fn,state_bounds Z hw env fn start ?_,move,?_⟩
  · intro n m k j nm nk mj
    refine ⟨(move n m k j nm nk mj).1,?_⟩
    intro x y nx my kx
    rcases step n m k j nm nk mj with hit | old
    · exact safe n m k j x y nm nx my kx hit
    exact env.step n m x y nm nx my k kx j (.inl old.2)
  intro n m k j nm nk mj r hit
  have take := (step n m k j nm nk mj).resolve_right (fun h => h.1 ⟨r,hit⟩)
  obtain_dep ⟨y,ny,jy⟩ := (sound _ _ _ take).2.2
  obtain_dep ⟨z,nz,rz⟩ := (sound _ _ _ hit).2.2
  have eq := fq.1.2 n y z ny nz
  subst z
  exact unique_digit Z code jy rz

/-- Follow a proposed move exactly when it extends the word, decides
the required digit and respects the budget. Invalid codes are harmless. -/
theoremₛ play (hw : M.IsOmega w) (code : Codes pairs w E)
    (env : Envelope pairs w f g K) (ff : M.IsSetFunctionFromTo pairs f w w)
    (defaultMove : ∀ k j, Entry_d M k j f → Move_d M J k j)
    (fq : M.IsSetFunctionFromTo pairs q w w) : ∃ F, Run pairs w J E K g q F := by
  let ρ := ((((((Definable.nilEnv w).push w).push J).push E).push f).push g).push q
  let φ : UnarySchema (6+2) := {
    code := closedₛ play_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel n k j : φ.denote ((ρ.push n).push k) j ↔ Play_d M w J E f g q n k j :=
    readₛ play_sat_l M Z.1 (((ρ.push n).push k).push j)
      (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,run⟩ := play_bounded Z hw code env ff defaultMove fq φ ρ
    (Prediction_d M w J E g q) rel
    (fun _ _ _ hit => ⟨hit.1,hit.2.1,hit.2.2.2⟩) (by
      intro n m k j x y nm nx my kx hit
      obtain_dep ⟨z,kz,le⟩ := hit.2.2.1
      have zy := env.step n m x y nm nx my k kx z (.inr kz)
      rcases le with eq | lt
      · exact eq.symm ▸ zy
      exact ((hw.isOrdinal kp).mem (env.fn.output_mem_of_pairMember my)).transitive z zy j lt)
  exact ⟨F,run.fn,run.inside,run.move,run.follow⟩

/-- A correct prediction of the initial table agrees with the guide
at the current, possibly adaptively chosen, state. -/
theoremₛ visit_on_match (hw : M.IsOmega w) (fg : M.IsSetFunctionFromTo pairs g w w)
    (env : Envelope pairs w f g K) (play : Run pairs w J E K g q F)
    (fh : M.IsSetFunctionFromTo pairs h w w) (guide : Guide_d M S J R h)
    (le : LeStar M w h g) (enc : CodeRun_d M E K h d)
    (often : Stem.Matches_d M w q d) (hi : M.mem i w) :
    ∃ m j, Entry_d M m j F ∧ ∀ r, Entry_d M j r J →
      ∃ t, M.mem t S ∧ Entry_d M i t R ∧ M.MemberSubset t r := by
  obtain_dep ⟨a,ha,after⟩ := le
  obtain_dep ⟨b,hb,ab,ib⟩ := above_two Z hw ha hi
  obtain_dep ⟨n,hn,bn,y,_,ny,dy⟩ := often b hb
  obtain_dep ⟨m,nm,hm⟩ := hw.1.2 n hn
  obtain_dep ⟨k,hk,nk⟩ := play.fn.2.2 n hn
  obtain_dep ⟨j,mj⟩ := (play.fn.2.1 m).mp hm
  obtain ⟨sub,inside⟩ := play.inside n k nk
  obtain_dep ⟨x,nx⟩ := (env.fn.2.1 n).mp hn
  obtain_dep ⟨u,uy,read⟩ := enc n x y nx dy
  obtain_dep ⟨r,hr,kr⟩ := fh.2.2 k hk
  have tr := ((hw.isOrdinal kp).mem hn).transitive b bn
  have visit := guide k r kr
  obtain_dep ⟨v,kv⟩ := (fg.2.1 k).mp hk
  have pred : Prediction_d M w J E g q n k r :=
    ⟨hr,visit.1,⟨v,kv,after k hk (sub a (tr a ab)) r v kr kv⟩,y,ny,u,uy,
      read k (inside x nx) r kr⟩
  have eq := play.follow n m k j nm nk mj r pred
  subst r
  exact ⟨m,j,mj,fun t jt => visit.2 t jt i (sub i (tr i ib))⟩

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
