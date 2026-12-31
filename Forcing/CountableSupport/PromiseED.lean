import PromiseTrace
import NaturalGeneric

/-! The ultrafilter limit of a ranked ED promise. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Stem.Limit
open FilterZF
variable {w X N b B A T s t m p q f g i j a k n y v u r Y F G H J L U E P S : M.Domain}
variable {C R : BinarySchema 1}

private theoremₛ blocked_eq (hi : M.mem i w)
    (ff : M.IsSetFunctionFromTo pairs f w w) (pair : KPair_d M v i y)
    (bad : ¬ Admits (M := M) diffTest w v f) : Entry_d M i y f := by
  obtain_dep ⟨x,_,ix⟩ := ff.2.2 i hi
  suffices x = y by exact this ▸ ix
  apply Classical.byContradiction
  intro no
  apply bad
  apply (diff_read Z w v f).mpr
  intro j _ a c ja jc eq
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair ja
  exact no ((ff.1.2 i x c ix jc).trans (Z.1.eq_of_same_members c y eq))

/-- Two putative limit values at one coordinate are realized by a
single old function. Its functionality identifies them. -/
theoremₛ unique_ed (hw : M.IsOmega w) (filter : Free pairs w U)
    (ranked : Ranked pairs natStemTest w A m s J L) (hi : M.mem i w)
    (one : LimitValue_d M diffTest w L U a i y) (two : LimitValue_d M diffTest w L U a i u) :
    y = u := by
  obtainₛ O,empty := ⟪∅[M]⟫
  obtain_dep ⟨D,ins⟩ := KP.exists_insert kp O y
  obtain_dep ⟨X,add⟩ := KP.exists_insert kp D u
  have fin := ZF.finite_insert_l pairs zf hw
    (ZF.finite_insert_l pairs zf hw (ZF.finite_empty_l pairs zf hw empty) ins) add
  have hy := (add y).mpr (.inl ((ins y).mpr (.inr rfl)))
  have hu := (add u).mpr (.inr rfl)
  obtain_dep ⟨F,ok,f,hf,all⟩ := reflect Z hw filter ranked (R := diffTest) hi fin ⟨y,hy⟩
    (a := a) (by
      intro z hz
      rcases (add z).mp hz with zd | rfl
      · rcases (ins z).mp zd with zo | rfl
        · exact (empty z zo).elim
        exact one
      exact two)
  have ff := ((nat_read Z w s F).mp ok).2.2 f hf
  obtain_dep ⟨x,xy,bad⟩ := all y hy
  obtain_dep ⟨v,vu,no⟩ := all u hu
  exact ff.1.2 i y u (blocked_eq Z hi ff xy bad) (blocked_eq Z hi ff vu no)

variable (M : Structure.{u}) in
private set_predicate Pick_d / pick_m (w L U a i z) in M :=
  ⟪∀ y ∈ w, limitValue_sat_l[diffTest] (w,L,U,a,i,y) →
    Formula.satisfies_extensionalEq_iff_eq(y,z)⟫

/-- Represent every limit obstruction by one ordinary ED promise.
A coordinate with no persistent value can use its own index. -/
theoremₛ ed_promise (hw : M.IsOmega w) (filter : Free pairs w U)
    (ranked : Ranked pairs natStemTest w A m s J L) (a : M.Domain) :
    ∃ g, M.IsSetFunctionFromTo pairs g w w ∧ Guards_d M diffTest w L U a g := by
  let ρ := ((((Definable.nilEnv w).push w).push L).push U).push a
  let φ : BinarySchema 4 := {
    code := closedₛ pick_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i z : φ.denote ρ i z ↔ Pick_d M w L U a i z :=
    readₛ pick_sat_l M Z.1 ((ρ.push i).push z)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨g,fg,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro i hi
    by_cases any : ∃ z, M.mem z w ∧ LimitValue_d M diffTest w L U a i z
    · obtain_dep ⟨z,hz,hit⟩ := any
      exact ⟨z,hz,(rel i z).mpr (fun _ _ h => unique_ed Z hw filter ranked hi h hit)⟩
    exact ⟨i,hi,(rel i i).mpr (fun y hy h => (any ⟨y,hy,h⟩).elim)⟩)
  refine ⟨g,fg,?_⟩
  intro i hi y hy x pair ok hit
  obtain_dep ⟨z,_,iz⟩ := fg.2.2 i hi
  have eq := (rel i z).mp (law i z iz) y hy ⟨x,pair,hit⟩
  subst z
  exact (diff_read Z w x g).mp ok i hi y y pair iz (fun _ => Iff.rfl)

end Stem.Limit


end InfinitaryCombinatorics.CountableSupport
