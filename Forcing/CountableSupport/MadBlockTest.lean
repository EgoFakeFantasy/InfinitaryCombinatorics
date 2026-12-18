import MadTightCH
import BlockRows
import FiniteCharacter
import YesMetaZFC.SetTheory.Card.FiniteFamilySpace

/-! Finite blocks and a countable-exception property for almost disjoint families. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Mad.Blocks
variable {w κ A C L B S D V T X Y E J F K H G i j k m n a b s x y p q r f e t P W γ δ α : M.Domain}

section
variable (M : Structure.{u})

/-- Some digit strictly between i and n is covered neither by a nor
by the finite list L. -/
set_predicate Gap_d / gap_m (L i n a) in M :=
  ⟪∃ m ∈ n, i ∈ m ∧ ¬ m ∈ a ∧ ∀ x ∈ L, ¬ m ∈ x⟫

set_predicate Fresh_d / fresh_m (L i s) in M :=
  ⟪(∃ m, m ∈ s) ∧ ∀ m ∈ s, i ∈ m ∧ ∀ a ∈ L, ¬ m ∈ a⟫

end

section
variable (I : kpair_convention_l.Interpretation M)

/-- All smallness conditions are internal, including the bound on L.
Only the endpoint n must work for the whole exceptional family. -/
set_predicate Gaps_d / gaps_m (w A Y) in M using I :=
  ⟪∀ L, L ⊆ A → finite_sat_l(w,L) → ∀ i ∈ w, ∃ n ∈ w, ∀ a ∈ Y, gap_sat_l(L,i,n,a)⟫

set_predicate Protected_d / protected_m (w A) in M using I :=
  ⟪∀ Y, Y ⊆ A → Gaps_d(w,A,Y) → Formula.satisfies_cardinalLessOrEqual_iff(Y,w)⟫

/-- A family of finite blocks has fresh members past every cutoff,
disjoint from every prescribed finite subfamily. -/
set_predicate Live_d / live_m (w A T) in M using I :=
  ⟪∀ L, L ⊆ A → finite_sat_l(w,L) → ∀ i ∈ w, ∃ s ∈ T, fresh_sat_l(L,i,s)⟫
end

def Space (I : kpair_convention_l.Interpretation M) (w D : M.Domain) : Prop :=
  ∀ s, M.mem s D ↔ M.MemberSubset s w ∧ Finite_d I w s

theoremₛ space (hw : M.IsOmega w) :
    ∃ D, Space pairs w D ∧ M.CardinalLessOrEqual pairs D w := by
  have refl : M.CardinalLessOrEqual pairs w w := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  exact ZF.finite_family_space_l pairs zf hw ⟨ZF.omega_cardinal_l pairs zf hw,refl⟩ refl

/-- Code an exceptional family by the finite blocks omitted by all of
its members. This code is a subset of a countable set even if Y is large. -/
theoremₛ omitted (hw : M.IsOmega w) (blocks : Space pairs w D)
    (some : ∃ a, M.mem a Y) (bad : Gaps_d pairs w A Y) :
    ∃ T, M.MemberSubset T D ∧ Live_d pairs w A T ∧
      ∀ a, M.mem a Y → ∀ s, M.mem s T → ¬ M.MemberSubset s a := by
  obtainₛ T,mem := ⟪s ∈ D | ∀ a ∈ Y, ¬ (s ⊆ a)⟫
  refine ⟨T,fun s hs => ((mem s).mp hs).1,?_,fun a ha s hs => ((mem s).mp hs).2 a ha⟩
  intro L la fin i hi
  obtain_dep ⟨n,hn,miss⟩ := bad L la fin i hi
  obtainₛ s,cut := ⟪m ∈ n | i ∈ m ∧ ∀ x ∈ L, ¬ m ∈ x⟫
  have sub : M.MemberSubset s n := fun m hm => ((cut m).mp hm).1
  have sd := (blocks s).mpr ⟨fun m hm => (hw.isOrdinal kp).transitive n hn m (sub m hm),
    n,hn,ZF.exists_inclusionInjection zf pairs sub⟩
  refine ⟨s,(mem s).mpr ⟨sd,?_⟩,?_,fun m hm => ((cut m).mp hm).2⟩
  · intro a ha inc
    obtain_dep ⟨m,mn,im,no,out⟩ := miss a ha
    exact no (inc m ((cut m).mpr ⟨mn,im,out⟩))
  obtain_dep ⟨a,ha⟩ := some
  obtain_dep ⟨m,mn,im,_,out⟩ := miss a ha
  have ms := (cut m).mpr ⟨mn,im,out⟩
  exact ⟨m,ms⟩

/-- A single omitted finite block provides a common endpoint. -/
theoremₛ of_omitted (hw : M.IsOmega w) (blocks : Space pairs w D)
    (sub : M.MemberSubset T D) (live : Live_d pairs w A T)
    (miss : ∀ a, M.mem a Y → ∀ s, M.mem s T → ¬ M.MemberSubset s a) :
    Gaps_d pairs w A Y := by
  intro L la fin i hi
  obtain_dep ⟨s,hs,_,out⟩ := live L la fin i hi
  obtain ⟨sw,finite⟩ := (blocks s).mp (sub s hs)
  obtain_dep ⟨n,hn,sn⟩ := ZF.finite_nat_bound_l pairs zf hw finite sw
  refine ⟨n,hn,fun a ha => ?_⟩
  apply Classical.byContradiction
  intro no
  exact miss a ha s hs fun m hm => Classical.byContradiction fun h =>
    no ⟨m,sn m hm,(out m hm).1,h,(out m hm).2⟩

end Mad.Blocks

end InfinitaryCombinatorics.CountableSupport
