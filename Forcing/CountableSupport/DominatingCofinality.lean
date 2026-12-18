import EventualNumbers

/-! Two independent lower bounds on cf(𝔡). -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Characteristics
open YesMetaZFC.SetTheory.Combinatorics
variable {w X Y P N F p h s k b d α γ : M.Domain}


section
variable (I : kpair_convention_l.Interpretation M)
private set_predicate EscapeRow_d / escapeRow_m (w C i f) in M using I :=
  ⟪∀ B, Formula.satisfies_orderedPairMem_iff(i,B,C) → ∀ g ∈ B, ¬ ev_le_sat_l(w,f,g)⟫
end

/-- A cofinal decomposition of a dominating family gives an
unbounded family of the length of the decomposition. The choice
of escaping reals and its range both live inside M. -/
theoremₛ b_le_cf_d (hw : M.IsOmega w) (space : M.IsFunctionSpace pairs N w w)
    (bn : Values.UnbLeast_d pairs w b) (dn : Values.DomLeast_d pairs w d)
    (cf : M.IsCofinality pairs γ d) : b = γ ∨ M.mem b γ := by
  obtain ⟨bc,hb⟩ := (b_number Z hw space b).mp bn
  obtain ⟨_,hd⟩ := (d_number Z hw space d).mp dn
  rcases KP.ordinal_trichotomy_l kp bc.1 cf.1.1 with eq | lt | gt
  · exact .inl eq
  · exact .inr lt
  exfalso
  obtain_dep ⟨F,⟨sub,dom⟩,cap⟩ := hd.1
  obtain_dep ⟨L,seq⟩ := cf.hasCofinalSequence
  obtain_dep ⟨Q,C,fn,small,cover⟩ := cuts Z seq cap
  let ρ := ((Definable.nilEnv w).push w).push C
  let φ : BinarySchema 2 := {
    code := closedₛ escapeRow_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i f : φ.denote ρ i f ↔ EscapeRow_d pairs w C i f :=
    readₛ escapeRow_sat_l pairs Z.1 ((ρ.push i).push f)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨A,af,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := γ) (Y := N) (by
    intro i hi
    obtain_dep ⟨B,_,ib⟩ := fn.2.2 i hi
    obtain_dep ⟨part,a,lt,size⟩ := small i B ib
    obtain_dep ⟨f,hf,esc⟩ := ev_not_dominating_l pairs hd lt (fun g hg => sub g (part g hg)) size
    exact ⟨f,hf,(rel i f).mpr (fun B' ib' => fn.1.2 i B B' ib ib' ▸ esc)⟩)
  obtainₛ U, ran := ⟪ranₛ(A)⟫
  have count := small_range Z cf.1.1 (ZF.exists_inclusionInjection zf pairs (fun _ h => h))
    af.1 af.2.1 ran
  have subset : M.MemberSubset U N := fun f hf =>
    ((ran f).mp hf).elim fun _ e => af.output_mem_of_pairMember e
  obtain_dep ⟨t,ht,bound⟩ := ev_small_bound_l pairs hb gt subset count
  obtain_dep ⟨g,hg,tg⟩ := dom t ht
  obtain_dep ⟨i,B,ib,gb⟩ := cover g hg
  obtain_dep ⟨f,_,entry⟩ := af.2.2 i (fn.input_mem_of_pairMember ib)
  exact (rel i f).mp (law i f entry) B ib g gb
    (ev_le_trans_l pairs kp hw ((space t).mp ht) ((space g).mp (sub g hg))
      (bound f ((ran f).mpr ⟨i,entry⟩)) tg)

/-- Mildenberger's bound, transferred to the same two predicates
as the concrete iteration theorems. -/
theoremₛ s_le_cf_d (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (space : M.IsFunctionSpace pairs N w w)
    (sn : Values.SplitLeast_d pairs w s) (dn : Values.DomLeast_d pairs w d)
    (cf : M.IsCofinality pairs γ d) : s = γ ∨ M.mem s γ := by
  obtain ⟨sc,hs⟩ := (split_number Z hw power s).mp sn
  obtain ⟨dc,hd⟩ := (d_number Z hw space d).mp dn
  exact sc.eq_or_mem_of_cardinalLessOrEqual zf pairs cf.1
    (ev_s_le_cf_d_l pairs Z hw power space sc dc hs hd cf)

theoremₛ b_regular (hw : M.IsOmega w) (space : M.IsFunctionSpace pairs N w w)
    (bn : Values.UnbLeast_d pairs w b) : M.IsRegularCardinal pairs b := by
  obtain ⟨bc,hb⟩ := (b_number Z hw space b).mp bn
  exact ev_b_regular_l pairs Z hw space bc hb

theoremₛ regular_of_split_continuum (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (continuum : M.IsCardinalOf pairs s P) (sn : Values.SplitLeast_d pairs w s) :
    M.IsRegularCardinal pairs s :=
  ev_split_continuum_regular_l pairs Z hw power continuum ((split_number Z hw power s).mp sn).2

theoremₛ bd_existence (hw : M.IsOmega w) (space : M.IsFunctionSpace pairs N w w) :
    ∃ b d γ, Values.UnbLeast_d pairs w b ∧ Values.DomLeast_d pairs w d ∧
      M.IsCofinality pairs γ d := by
  obtain_dep ⟨b,bc,hb⟩ := ev_b_exists_l pairs Z hw space
  obtain_dep ⟨d,dc,hd⟩ := ev_d_exists_l pairs Z hw space
  have lim := ZF.infiniteCardinal_isLimitOrdinal zf pairs hw (ZF.omega_cardinal_l pairs zf hw)
    ⟨dc,ZF.exists_inclusionInjection zf pairs
      (dc.1.transitive.memberSubset (ev_d_gt_omega_l pairs zf hw space dc hd))⟩
  obtain_dep ⟨γ,cf⟩ := ZF.cofinality_exists_l pairs zf lim
  exact ⟨b,d,γ,(b_number Z hw space b).mpr ⟨bc,hb⟩,(d_number Z hw space d).mpr ⟨dc,hd⟩,cf⟩

end Characteristics

end InfinitaryCombinatorics.CountableSupport
