import FrechetLinked
import SplittingUpper

/-! A uniform escape test for names over a countable Fréchet-linked cover. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Frechet
open Bounding
variable {w X N b B R D V F K H G L p f g k n i Y S q A : M.Domain}

variable (I : kpair_convention_l.Interpretation M) in
private set_predicate Estimate_d / estimate_m (w D V H A f) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f,w,w) ∧
    ∀ i n, entry_sat_l(i,n,f) → ceiling_sat_l(D,V,H,A,i,n)⟫

/-- One ground function eventually dominates the coordinate estimates
for all pieces. It depends only on the name table and the cover. -/
theoremₛ estimate (hw : M.IsOmega w) (T : Table M w D V H)
    (cover : Sigma_d pairs w D V) :
    ∃ h, M.IsSetFunctionFromTo pairs h w w ∧ ∀ p, M.mem p D →
      ∃ k, M.mem k w ∧ ∀ i, M.mem i w → M.mem k i → ∀ y, Entry_d M i y h →
        Below_d M D V H i y p := by
  obtain_dep ⟨S,count,has,linked⟩ := cover
  obtain_dep ⟨W,space⟩ := ZF.exists_functionSpace zf pairs w w
  let ρ := ((((Definable.nilEnv w).push w).push D).push V).push H
  let φ : BinarySchema 4 := {
    code := closedₛ estimate_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel A f : φ.denote ρ A f ↔ Estimate_d pairs w D V H A f :=
    readₛ estimate_sat_l pairs Z.1 ((ρ.push A).push f)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨J,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := S) (Y := W) (by
    intro A ha
    let η := ((((Definable.nilEnv w).push D).push V).push H).push A
    let ψ : BinarySchema 4 := {
      code := closedₛ ceiling_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
    have test i n : ψ.denote η i n ↔ Ceiling_d M D V H A i n :=
      readₛ ceiling_sat_l M Z.1 ((η.push i).push n)
        (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
    obtain_dep ⟨f,ff,pick⟩ := ZFC.uniformize_formula_l pairs Z ψ η (X := w) (Y := w) (by
      intro i hi
      obtain_dep ⟨n,hn,bound⟩ := ceiling Z T (linked A ha) hi
      exact ⟨n,hn,(test i n).mpr bound⟩)
    exact ⟨f,(space f).mpr ff,(rel A f).mpr
      ⟨ff,fun i n e => (test i n).mp (pick i n e)⟩⟩)
  obtainₛ Y,ran := ⟪ranₛ(J)⟫
  obtain_dep ⟨κ,one⟩ := ZF.exists_hartogsNumber zf pairs w
  have ord := hw.isOrdinal kp
  have wk := (one.2 w ord).mpr (ZF.exists_inclusionInjection zf pairs (fun _ h => h))
  obtain_dep ⟨h,fh,bound⟩ := countable_bounds Z hw one w Y wk
    (small_range Z ord count fn.1 fn.2.1 ran) (by
      intro f hy
      obtain_dep ⟨A,af⟩ := (ran f).mp hy
      exact (space f).mp (fn.output_mem_of_pairMember af))
  refine ⟨h,fh,fun p hp => ?_⟩
  obtain_dep ⟨A,ha,pa⟩ := has p hp
  obtain_dep ⟨f,_,af⟩ := fn.2.2 A ha
  obtain_dep ⟨k,hk,after⟩ := bound f ((ran f).mpr ⟨A,af⟩)
  obtain ⟨ff,all⟩ := (rel A f).mp (law A f af)
  refine ⟨k,hk,fun i hi ki y iy => ?_⟩
  obtain_dep ⟨n,_,entry⟩ := ff.2.2 i hi
  obtain_dep ⟨q,hq,qp,x,xn,mark⟩ := all i n entry p pa
  exact ⟨q,hq,qp,x,(ord.mem (fh.output_mem_of_pairMember iy)).transitive n
    (after i hi ki n y entry iy) x xn,mark⟩

variable (M : Structure.{u}) in
set_predicate Beats_d / beats_m (w H g k q) in M :=
  ⟪∃ i ∈ w, k ∈ i ∧ ∃ u, entry_sat_l(i,u,g) ∧ ∃ x ∈ u, mark_sat_l(H,i,x,q)⟫

/-- Judah–Shelah goodness for eventual domination. The same h works
below all conditions and against every ground g escaping it. -/
theoremₛ good (hw : M.IsOmega w) (T : Table M w D V H) (cover : Sigma_d pairs w D V) :
    ∃ h, M.IsSetFunctionFromTo pairs h w w ∧
      ∀ g, M.IsSetFunctionFromTo pairs g w w → ¬ LeStar M w g h →
        ∀ k, M.mem k w → ∀ p, M.mem p D →
          ∃ q, M.mem q D ∧ Entry_d M q p V ∧ Beats_d M w H g k q := by
  obtain_dep ⟨h,fh,est⟩ := estimate Z hw T cover
  refine ⟨h,fh,?_⟩
  intro g fg escape k hk p hp
  obtain_dep ⟨n,hn,later⟩ := est p hp
  obtain_dep ⟨l,hl,kl,nl⟩ := above_two Z hw hk hn
  apply Classical.byContradiction
  intro no
  apply escape
  refine ⟨l,hl,?_⟩
  intro i hi li u y iu iy
  have ord := hw.isOrdinal kp
  have tr := (ord.mem hi).transitive l li
  have hu := fg.output_mem_of_pairMember iu
  rcases ord.wellOrder.linear.compare u hu y (fh.output_mem_of_pairMember iy) with eq | uy | yu
  · exact Or.inl (Z.1.eq_of_same_members u y eq)
  · exact Or.inr uy
  obtain_dep ⟨q,hq,qp,x,xy,mark⟩ := later i hi (tr n nl) y iy
  exact (no ⟨q,hq,qp,i,hi,tr k kl,u,iu,x,(ord.mem hu).transitive y yu x xy,mark⟩).elim

end Frechet


end InfinitaryCombinatorics.CountableSupport
