import BinaryBudget

/-! Selecting two extensions per node on a Sacks front. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace BinaryTree
open YesMetaZFC.SetTheory.Descriptive
variable {ω B S A T p q r s t x y u v a n m k i j : M.Domain}
local_alias "sp" => Fseq_space_d pairs ω B S
local_alias "perf" => Perfect_d pairs ω B S

open Miller
variable {b : Bool}
local_alias "ord" => Order pairs ω B S A T b

variable {X H J N L K : M.Domain}

variable {D V W Y E C G d l f h z w c o Z₀ P F U g : M.Domain}

section
variable (I : kpair_convention_l.Interpretation M)
private set_predicate SplitAt_d / splitAt_m (ω B p m s t) in M using I :=
  ⟪s ⊆ t ∧ (∃ l ∈ m, Formula.satisfies_isSequenceOfLength_iff(t,l)) ∧
    ∀ a ∈ B, ∃ v ∈ p, fseq_end_sat_l(ω,v,t,a)⟫

private set_predicate Branch_d / branch_m (ω F p m c x) in M using I :=
  ⟪Formula.satisfies_isSequenceOfLength_iff(x,m) ∧
    ∃ s a t, kpair_sat_l(c,s,a) ∧ entry_sat_l(s,t,F) ∧
      ∃ v ∈ p, fseq_end_sat_l(ω,v,t,a) ∧ v ⊆ x⟫
end

private theoremₛ splits (raise : Raise_d pairs ω B p n m) (level : Level_d pairs p n L) :
    ∃ F, M.IsSetFunctionFromTo pairs F L p ∧
      ∀ s t, Entry_d M s t F → SplitAt_d pairs ω B p m s t := by
  let ρ := ((((Definable.nilEnv ω).push ω).push B).push p).push m
  let φ : BinarySchema 4 := {
    code := closedₛ splitAt_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel s t : φ.denote ρ s t ↔ SplitAt_d pairs ω B p m s t :=
    readₛ splitAt_sat_l pairs Z.1 ((ρ.push s).push t)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := L) (Y := p) (by
    intro s hs
    obtain_dep ⟨t,ht,h⟩ := raise.2 s (level s hs).1 (level s hs).2
    exact ⟨t,ht,(rel s t).mpr h⟩)
  exact ⟨F,fn,fun s t st => (rel s t).mp (law s t st)⟩

private theoremₛ branch (hw : M.IsOmega ω) (h : perf p) (hm : M.mem m ω)
    (split : SplitAt_d pairs ω B p m s t) (ha : M.mem a B) (st : Entry_d M s t F)
    (sa : KPair_d M c s a) : ∃ x, M.mem x p ∧ Branch_d pairs ω F p m c x := by
  obtain_dep ⟨l,lm,lt⟩ := split.2.1
  obtain_dep ⟨v,hv,e⟩ := split.2.2 a ha
  have ord := hw.isOrdinal kp
  obtain_dep ⟨k,sk,_⟩ := hw.1.2 l (ord.transitive m hm l lm)
  have km : M.MemberSubset k m := by
    intro i hi
    rcases (sk i).mp hi with il | same
    · exact (ord.mem hm).transitive l lm i il
    exact (Z.1.eq_of_same_members i l same).symm ▸ lm
  obtain_dep ⟨x,hx,lx,comp⟩ := through Z hw h hv hm
  have inc := initial Z hw h.2.1 (h.2.2.1.1 v hv) (h.2.2.1.1 x hx)
    (next_length Z e lt sk) lx km comp
  exact ⟨x,hx,lx,s,a,t,sa,st,v,hv,e,inc⟩

/-- Exactly one chosen extension for each pair of a previous node
and a digit. The split heights themselves can differ between cones. -/
theoremₛ choose_front (hw : M.IsOmega ω) (h : perf p) (hm : M.mem m ω)
    (raise : Raise_d pairs ω B p n m) (level : Level_d pairs p n L)
    (prod : M.IsCartesianProduct pairs P L B) :
    ∃ U, Level_d pairs p m U ∧
      (∀ k, M.IsOrdinal k → M.CardinalLessOrEqual pairs P k → M.CardinalLessOrEqual pairs U k) ∧
      ∀ s, M.mem s L → ∃ t, M.mem t p ∧ M.MemberSubset s t ∧
        (∃ l, M.mem l m ∧ M.IsSequenceOfLength pairs t l) ∧
        ∀ a, M.mem a B → ∃ v, M.mem v p ∧ Fseq_end_d pairs ω v t a ∧
          ∃ x, M.mem x U ∧ M.MemberSubset v x := by
  obtain_dep ⟨F,ff,law⟩ := splits Z raise level
  let ρ := ((((Definable.nilEnv ω).push ω).push F).push p).push m
  let φ : BinarySchema 4 := {
    code := closedₛ branch_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel c x : φ.denote ρ c x ↔ Branch_d pairs ω F p m c x :=
    readₛ branch_sat_l pairs Z.1 ((ρ.push c).push x)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨G,fn,sel⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := P) (Y := p) (by
    intro c hc
    obtain_dep ⟨s,hs,a,ha,sa⟩ := (prod c).mp hc
    obtain_dep ⟨t,_,st⟩ := ff.2.2 s hs
    obtain_dep ⟨x,hx,ok⟩ := branch Z hw h hm (law s t st) ha st sa
    exact ⟨x,hx,(rel c x).mpr ok⟩)
  obtainₛ U,ran := ⟪ranₛ(G)⟫
  refine ⟨U,?_,fun k hk cap => small_range Z hk cap fn.1 fn.2.1 ran,?_⟩
  · intro x hx
    obtain_dep ⟨c,cx⟩ := (ran x).mp hx
    exact ⟨fn.output_mem_of_pairMember cx,((rel c x).mp (sel c x cx)).1⟩
  intro s hs
  obtain_dep ⟨t,ht,st⟩ := ff.2.2 s hs
  have fork := law s t st
  refine ⟨t,ht,fork.1,fork.2.1,?_⟩
  intro a ha
  obtain_dep ⟨c,sa⟩ := pairs.total s a
  obtain_dep ⟨x,_,cx⟩ := fn.2.2 c ((prod c).mpr ⟨s,hs,a,ha,sa⟩)
  obtain_dep ⟨_,r,b,u,rb,ru,v,hv,e,vx⟩ := (rel c x).mp (sel c x cx)
  obtain ⟨rfl,rfl⟩ := pairs.injective sa rb
  exact ⟨v,hv,ff.1.2 s u t ru st ▸ e,x,(ran x).mpr ⟨c,cx⟩,vx⟩

end BinaryTree
end InfinitaryCombinatorics.CountableSupport
