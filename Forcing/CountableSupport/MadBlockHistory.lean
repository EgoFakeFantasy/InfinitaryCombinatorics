import MadBlockChoice

/-! Transfinite choice with persistent finite-block requirements. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Mad.Blocks
variable {w κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r f e t P W γ δ α : M.Domain}

variable (M : Structure.{u}) in
set_predicate Past_d / past_m (S H C) in M :=
  ⟪∀ x, x ∈ C ↔ x ∈ S ∨ ∃ j, entry_sat_l(j,x,H)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Extend_d / extend_m (w S E H X) in M using I :=
  ⟪∃ i C, Formula.satisfies_isSequenceOfLength_iff(H,i) ∧ past_sat_l(S,H,C) ∧
    infiniteReal_sat_l(w,X) ∧ (∀ a ∈ C, ¬ meetsInf_sat_l(w,X,a)) ∧
    ∀ T, early_sat_l(E,i,T) → live_sat_l(w,C,T) → ∃ s ∈ T, s ⊆ X⟫

/-- Meet *every* still-live requirement of earlier rank, so a task
positive for the final family will have only countably many exceptions. -/
theoremₛ extend_at (hw : M.IsOmega w) (one : M.IsHartogsNumber pairs κ w)
    (base : Seed pairs w S) (blocks : Space pairs w D) (py : M.IsPowerSetOf W D)
    (rank : M.IsSetInjectionFromTo pairs E W κ)
    (hi : M.mem i κ) (seq : M.IsSequenceOfLength pairs H i)
    (out : ∀ j X, Entry_d M j X H → ∀ a, M.mem a S → ¬ MeetsInf_d M w X a) :
    ∃ X, Extend_d pairs w S E H X := by
  have count := (one.2 i (one.1.mem hi)).mp hi
  obtain_dep ⟨R,ran⟩ := ZF.exists_range_of_setFunction zf pairs seq.2.1 seq.2.2
  obtain_dep ⟨C,join⟩ := KP.exists_unionOfTwo kp S R
  have past : Past_d M S H C := fun x => (join x).trans (or_congr Iff.rfl (ran x))
  have old a (ha : M.mem a S) x (hx : M.mem x C) (hit : MeetsInf_d M w a x) : a = x := by
    rcases (past x).mp hx with h | ⟨j,jx⟩
    · exact base.ad a ha x h hit
    exact (out j x jx a ha (meets_swap hit)).elim
  have small := ZF.countable_union_two_l pairs zf hw base.small
    (small_range Z (hw.isOrdinal kp) count seq.2.1 seq.2.2 ran) join
  obtainₛ B,mem := ⟪T ∈ W | early_sat_l(E,i,T) ∧ live_sat_l(w,C,T)⟫ using pairs
  obtain_dep ⟨j,hj⟩ := rank_bound Z rank (show M.MemberSubset B W from
    fun T ht => ((mem T).mp ht).1) (i := i) (fun T ht => ((mem T).mp ht).2.1)
  obtain_dep ⟨k,hk⟩ := count
  obtain_dep ⟨X,big,ad,hit⟩ := diagonal Z hw base old blocks small
    (ZF.exists_compositionInjection zf pairs hj hk)
    (fun T ht => ⟨(py T).mp ((mem T).mp ht).1,((mem T).mp ht).2.2⟩)
  refine ⟨X,i,C,seq,past,big,ad,fun T early live => hit T ((mem T).mpr ⟨?_,early,live⟩)⟩
  obtain_dep ⟨r,_,tr⟩ := early
  exact rank.1.input_mem_of_pairMember tr

/-- The model's transfinite dependent choice produces a graph of
length its own ω₁. Every value is new, including at limit stages. -/
theoremₛ history (hw : M.IsOmega w) (one : M.IsHartogsNumber pairs κ w)
    (base : Seed pairs w S) (blocks : Space pairs w D) (py : M.IsPowerSetOf W D)
    (rank : M.IsSetInjectionFromTo pairs E W κ) :
    ∃ F, M.IsSequenceOfLength pairs F κ ∧ ∀ i X, Entry_d M i X F →
      InfiniteReal_d M w X ∧ (∀ a, M.mem a S → ¬ MeetsInf_d M w X a) ∧
      (∀ j, M.mem j i → ∀ a, Entry_d M j a F → ¬ MeetsInf_d M w X a) ∧
      ∀ A, Past_d M S F A → ∀ T, Early_d M E i T → Live_d pairs w A T →
        ∃ s, M.mem s T ∧ M.MemberSubset s X := by
  let ρ := (((Definable.nilEnv w).push w).push S).push E
  let φ : BinarySchema 3 := {
    code := closedₛ extend_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel H X : φ.denote ρ H X ↔ Extend_d pairs w S E H X :=
    readₛ extend_sat_l pairs Z.1 ((ρ.push H).push X)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  have step i H (hi : M.mem i κ) (hs : M.IsRecursiveSequence pairs (φ.denote ρ) H i) :
      ∃ X, φ.denote ρ H X := by
    obtain_dep ⟨X,ok⟩ := extend_at Z hw one base blocks py rank hi hs.1 (by
      intro j x jx a ha
      obtain_dep ⟨t,_,run⟩ := hs.2 j ((hs.1.2.2 j).mpr ⟨x,jx⟩) x jx
      obtain_dep ⟨_,C,_,past,_,ad,_⟩ := (rel t x).mp run
      exact ad a ((past a).mpr (Or.inl ha)))
    exact ⟨X,(rel H X).mpr ok⟩
  obtain_dep ⟨F,seq⟩ := ZFC.transfinite_dependent_choice_l pairs Z hw one.1 φ ρ step
  refine ⟨F,seq.1,fun i X ix => ?_⟩
  have hi := (seq.1.2.2 i).mpr ⟨X,ix⟩
  obtain_dep ⟨H,cut,run⟩ := seq.2 i hi X ix
  obtain_dep ⟨k,C,len,past,big,ad,hit⟩ := (rel H X).mp run
  have eq := len.2.2.eq Z.1 (seq.1.restriction hi cut).2.2
  subst k
  refine ⟨big,fun a ha => ad a ((past a).mpr (.inl ha)),
    fun j ji a ja => ad a ((past a).mpr (.inr ⟨j,(cut.2 j a).mpr ⟨ji,ja⟩⟩)),?_⟩
  intro A all T early live
  apply hit T early
  intro L lc
  apply live L
  intro a ha
  rcases (past a).mp (lc a ha) with h | ⟨j,ja⟩
  · exact (all a).mpr (Or.inl h)
  exact (all a).mpr (Or.inr ⟨j,((cut.2 j a).mp ja).2⟩)

end Mad.Blocks

end InfinitaryCombinatorics.CountableSupport
