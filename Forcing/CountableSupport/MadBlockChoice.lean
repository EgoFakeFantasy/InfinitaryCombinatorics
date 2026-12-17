import MadBlockSeed

/-! Countably many live finite-block demands at one stage. -/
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

section
variable (M : Structure.{u})

private set_predicate PickBlock_d / pickBlock_m (C e J k s) in M :=
  ⟪(∃ m, m ∈ s) ∧ (∀ m ∈ s, k ∈ m ∧ ∀ a ∈ C, early_sat_l(e,k,a) → ¬ m ∈ a) ∧
    ∀ T, entry_sat_l(T,k,J) → s ∈ T⟫

private set_predicate BlockBound_d / blockBound_m (F k t) in M :=
  ⟪∀ s, entry_sat_l(k,s,F) → s ⊆ t⟫
end

/-- Pick a finite block at each k. A scheduled task is met as long as
it is positive for C. An unused index still contributes a fresh point. -/
private theoremₛ choose (hw : M.IsOmega w) (base : Seed pairs w S)
    (old : ∀ a, M.mem a S → ∀ x, M.mem x C → MeetsInf_d M w a x → a = x)
    (blocks : Space pairs w D) (inj : M.IsSetInjectionFromTo pairs e C w)
    (index : M.IsSetInjectionFromTo pairs J B w)
    (tasks : ∀ T, M.mem T B → M.MemberSubset T D ∧ Live_d pairs w C T) :
    ∃ F, M.IsSetFunctionFromTo pairs F w D ∧
      ∀ k s, Entry_d M k s F → PickBlock_d M C e J k s := by
  let ρ := (((Definable.nilEnv w).push C).push e).push J
  let φ : BinarySchema 3 := {
    code := closedₛ pickBlock_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel k s : φ.denote ρ k s ↔ PickBlock_d M C e J k s :=
    readₛ pickBlock_sat_l M Z.1 ((ρ.push k).push s)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := D) (by
    intro k hk
    obtainₛ L,mem := ⟪a ∈ C | early_sat_l(e,k,a)⟫
    have sub : M.MemberSubset L C := fun a ha => ((mem a).mp ha).1
    have fin : Finite_d pairs w L :=
      ⟨k,hk,rank_bound Z inj sub (fun a ha => ((mem a).mp ha).2)⟩
    have build s (fresh : Fresh_d M L k s) (atK : ∀ T, Entry_d M T k J → M.mem s T) :=
      (rel k s).mpr ⟨fresh.1,fun m hm => ⟨(fresh.2 m hm).1,fun a ha early =>
        (fresh.2 m hm).2 a ((mem a).mpr ⟨ha,early⟩)⟩,atK⟩
    by_cases used : ∃ T, Entry_d M T k J
    · obtain_dep ⟨T,tk⟩ := used
      obtain ⟨td,live⟩ := tasks T (index.1.input_mem_of_pairMember tk)
      obtain_dep ⟨s,hs,fresh⟩ := live L sub fin k hk
      exact ⟨s,td s hs,build s fresh (fun U uk => index.2 T U k tk uk ▸ hs)⟩
    obtain_dep ⟨s,hs,fresh⟩ := reserve Z hw base old blocks sub fin hk
    exact ⟨s,hs,build s fresh (fun T tk => (used ⟨T,tk⟩).elim)⟩)
  exact ⟨F,fn,fun k s ks => (rel k s).mp (law k s ks)⟩

/-- A single cutoff suffices for the union of the first i+1 blocks. -/
theoremₛ prefix_bound (hw : M.IsOmega w) (blocks : Space pairs w D)
    (fn : M.IsSetFunctionFromTo pairs F w D) (hi : M.mem i w) :
    ∃ b, M.mem b w ∧ ∀ k s, (M.mem k i ∨ k = i) → Entry_d M k s F → M.MemberSubset s b := by
  let ρ := (Definable.nilEnv w).push F
  let φ : BinarySchema 1 := {
    code := closedₛ blockBound_m (.bound 2) (.bound 1) .newest }
  have rel k t : φ.denote ρ k t ↔ BlockBound_d M F k t :=
    readₛ blockBound_sat_l M Z.1 ((ρ.push k).push t)
      (.bound 2) (.bound 1) .newest
  obtain_dep ⟨g,fg,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro k hk
    obtain_dep ⟨s,hs,ks⟩ := fn.2.2 k hk
    obtain ⟨sw,fin⟩ := (blocks s).mp hs
    obtain_dep ⟨t,ht,st⟩ := ZF.finite_nat_bound_l pairs zf hw fin sw
    exact ⟨t,ht,(rel k t).mpr (fun u ku => fn.1.2 k s u ks ku ▸ st)⟩)
  obtain_dep ⟨b,hb,bound⟩ := ZF.omega_prefix_bound_l zf hw fg hi
  refine ⟨b,hb,fun k s ki ks m hm => ?_⟩
  obtain_dep ⟨t,_,kt⟩ := fg.2.2 k (fn.input_mem_of_pairMember ks)
  exact ((hw.isOrdinal kp).mem hb).transitive t (bound k t ki kt) m
    ((rel k t).mp (law k t kt) s ks m hm)

/-- Diagonalize over a countable family of live requirements while
remaining almost disjoint from every member of C. -/
theoremₛ diagonal (hw : M.IsOmega w) (base : Seed pairs w S)
    (old : ∀ a, M.mem a S → ∀ x, M.mem x C → MeetsInf_d M w a x → a = x)
    (blocks : Space pairs w D) (small : M.CardinalLessOrEqual pairs C w)
    (size : M.CardinalLessOrEqual pairs B w)
    (tasks : ∀ T, M.mem T B → M.MemberSubset T D ∧ Live_d pairs w C T) :
    ∃ X, InfiniteReal_d M w X ∧ (∀ a, M.mem a C → ¬ MeetsInf_d M w X a) ∧
      ∀ T, M.mem T B → ∃ s, M.mem s T ∧ M.MemberSubset s X := by
  obtain_dep ⟨e,inj⟩ := small
  obtain_dep ⟨J,index⟩ := size
  obtain_dep ⟨F,fn,pick⟩ := choose Z hw base old blocks inj index tasks
  obtainₛ R,ran := ⟪ranₛ(F)⟫
  obtainₛ X,un := ⟪⋃R⟫
  have inside k s (ks : Entry_d M k s F) : M.MemberSubset s X :=
    fun m hm => (un m).mpr ⟨s,(ran s).mpr ⟨k,ks⟩,hm⟩
  have sub : M.MemberSubset X w := by
    intro m hm
    obtain_dep ⟨s,hs,ms⟩ := (un m).mp hm
    obtain_dep ⟨k,ks⟩ := (ran s).mp hs
    exact ((blocks s).mp (fn.output_mem_of_pairMember ks)).1 m ms
  refine ⟨X,⟨sub,fun k hk => ?_⟩,?_,?_⟩
  · obtain_dep ⟨s,_,ks⟩ := fn.2.2 k hk
    obtain_dep ⟨m,ms⟩ := (pick k s ks).1
    exact ⟨m,inside k s ks m ms,((pick k s ks).2.1 m ms).1⟩
  · intro a ha meet
    obtain_dep ⟨i,hi,ai⟩ := inj.1.2.2 a ha
    obtain_dep ⟨b,hb,bound⟩ := prefix_bound Z hw blocks fn hi
    obtain_dep ⟨m,mx,ma,bm⟩ := meet b hb
    obtain_dep ⟨s,hs,ms⟩ := (un m).mp mx
    obtain_dep ⟨k,ks⟩ := (ran s).mp hs
    have no (ki : M.mem k i ∨ k = i) :=
      KP.mem_irrefl_d kp m (((hw.isOrdinal kp).mem (sub m mx)).transitive b bm m (bound k s ki ks m ms))
    rcases (hw.isOrdinal kp).wellOrder.linear.compare k (fn.input_mem_of_pairMember ks) i hi with eq | ki | ik
    · exact no (.inr (Z.1.eq_of_same_members k i eq))
    · exact no (.inl ki)
    exact ((pick k s ks).2.1 m ms).2 a ha ⟨i,ik,ai⟩ ma
  intro T ht
  obtain_dep ⟨k,hk,tk⟩ := index.1.2.2 T ht
  obtain_dep ⟨s,_,ks⟩ := fn.2.2 k hk
  exact ⟨s,(pick k s ks).2.2 T tk,inside k s ks⟩

end Mad.Blocks

end InfinitaryCombinatorics.CountableSupport
