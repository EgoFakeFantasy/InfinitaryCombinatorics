import Formalizations.MeetingMADNegativeInner.PersistentActors
import CantorColumns
import YesMetaZFC.SetTheory.RelationChain

/-! Internal positive sparse thinning for the dual of an infinite MAD ideal.
The grid is an actual object of the model and the recursion is internal,
so this argument does not assume a standard or well-founded omega. -/
namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable (M : Structure.{u}) in
set_predicate ScheduledHit_d / scheduledHit_m (E J i y) in M :=
  ⟪∀ j t v a, kpair_sat_l(v,j,t) → entry_sat_l(v,i,E) →
    entry_sat_l(j,a,J) → y ∈ a⟫

variable (M : Structure.{u}) in
set_predicate SparseGap_d / sparseGap_m (f x y) in M :=
  ⟪x ∈ y ∧ ∀ t, entry_sat_l(x,t,f) → t ∈ y⟫

variable (M : Structure.{u}) in
set_predicate SparseStep_d / sparseStep_m (f E J i x y) in M :=
  ⟪i ∈ y ∧ SparseGap_d(f,x,y) ∧ ScheduledHit_d(E,J,i,y)⟫

variable {w A X f : M.Domain}

/-- Each fixed column of the internal integer grid is cofinal in omega. -/
theoremₛ grid_column_cofinal (hw : M.IsOmega w)
    {E j m : M.Domain} (g : CantorMass.Grid pairs w E)
    (hj : M.mem j w) (hm : M.mem m w) :
    ∃ i, M.mem i w ∧ M.mem m i ∧
      ∃ t v, KPair_d M v j t ∧ Entry_d M v i E := by
  obtain_dep ⟨s,sm,hs⟩ := hw.1.2 m hm
  obtain_dep ⟨k,ks,hk⟩ := hw.1.2 s hs
  obtain_dep ⟨D,law,sub,card,_⟩ := CantorMass.column Z hw g hk hj
  have ord := hw.isOrdinal kp
  have existsHigh : ∃ i, M.mem i D ∧ M.mem m i := by
    apply Classical.byContradiction
    intro no
    have ds : M.MemberSubset D s := by
      intro i hi
      rcases ord.compare_eq_l Z.1 (sub i hi) hm with eq | im | mi
      · subst i
        exact sm.predecessor_mem
      · exact (ord.mem hs).transitive m sm.predecessor_mem i im
      · exact (no ⟨i,hi,mi⟩).elim
    obtain_dep ⟨a,ha⟩ := card
    obtain_dep ⟨b,hb⟩ := ZF.exists_inclusionInjection zf pairs ds
    obtain_dep ⟨c,hc⟩ := ZF.exists_compositionInjection zf pairs ha hb
    exact ZF.finite_ordinal_not_le_l pairs zf hw k hk s ks.predecessor_mem ⟨c,hc⟩
  obtain_dep ⟨i,hi,mi⟩ := existsHigh
  obtain_dep ⟨t,_,v,jt,vi⟩ := (law i).mp hi
  exact ⟨i,sub i hi,mi,t,v,jt,vi⟩

/-- Positive sparse thinning, where every pair of points obeys the
prescribed ground function gap. -/
theoremₛ positive_sparse (hw : M.IsOmega w)
    (fam : MadFamily_d pairs w A) (pos : Positive_d pairs w A X)
    (fn : M.IsSetFunctionFromTo pairs f w w) :
    ∃ R, Positive_d pairs w A R ∧ M.MemberSubset R X ∧
      ∀ x, M.mem x R → ∀ y, M.mem y R → M.mem x y →
        ∀ t, Entry_d M x t f → M.mem t y := by
  obtain_dep ⟨H,sup,law⟩ := positive_support Z hw fam pos.1
  obtain_dep ⟨J,ji⟩ := omega_injection_of_not_finite Z hw (law.mp pos)
  obtain_dep ⟨E,grid⟩ := CantorMass.grid Z hw
  have grid' := grid
  obtain_dep ⟨W,_,ei⟩ := grid'
  have ord := hw.isOrdinal kp
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtain_dep ⟨a0,ha0,oa0⟩ := ji.1.2.2 o ho
  obtain_dep ⟨x0,hx0,_,_⟩ := ((sup a0).mp ha0).2 o ho
  let ρ := (((Definable.nilEnv f).push f).push E).push J
  let φ : UnarySchema (3+2) := {
    code := closedₛ sparseStep_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have stepRead i x y : φ.denote ((ρ.push i).push x) y ↔
      SparseStep_d M f E J i x y :=
    readₛ sparseStep_sat_l M Z.1 (((ρ.push i).push x).push y)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  have pick (i x a : M.Domain) (hi : M.mem i w) (hx : M.mem x X)
      (ha : M.mem a H) :
      ∃ y, M.mem y X ∧ M.mem y a ∧ M.mem i y ∧ SparseGap_d M f x y := by
    obtain_dep ⟨t,ht,xt⟩ := fn.2.2 x (pos.1 x hx)
    obtain_dep ⟨b,hb,ib,xb⟩ := above_two Z hw hi (pos.1 x hx)
    obtain_dep ⟨c,hc,bc,tc⟩ := above_two Z hw hb ht
    obtain_dep ⟨y,hy,ya,cy⟩ := ((sup a).mp ha).2 c hc
    have tr := (ord.mem (pos.1 y hy)).transitive c cy
    have bt := (ord.mem hc).transitive b bc
    exact ⟨y,hy,ya,tr i (bt i ib),tr x (bt x xb),
      fun v xv => (fn.1.2 x t v xt xv) ▸ tr t tc⟩
  obtain_dep ⟨G,gf,_,next⟩ := ZFC.indexed_choice_l pairs Z φ ρ hw hx0 (by
    intro i x hi hx
    by_cases h : ∃ j t v a, KPair_d M v j t ∧ Entry_d M v i E ∧ Entry_d M j a J
    · obtain_dep ⟨j,t,v,a,jt,vi,ja⟩ := h
      obtain_dep ⟨y,hy,ya,iy,gap⟩ := pick i x a hi hx (ji.1.output_mem_of_pairMember ja)
      refine ⟨y,hy,(stepRead i x y).mpr ⟨iy,gap,?_⟩⟩
      intro j' t' v' a' jt' v'i j'a
      have vv := ei.2 v v' i vi v'i
      subst v'
      have jj := (kpair_injective_l M jt jt').1
      subst j'
      exact (ji.1.1.2 j a a' ja j'a) ▸ ya
    · obtain_dep ⟨y,hy,_,iy,gap⟩ := pick i x a0 hi hx ha0
      exact ⟨y,hy,(stepRead i x y).mpr ⟨iy,gap,fun j t v a jt vi ja =>
        (h ⟨j,t,v,a,jt,vi,ja⟩).elim⟩⟩)
  let η := (Definable.nilEnv f).push f
  let ψ : BinarySchema 1 := {code := closedₛ sparseGap_m (.bound 2) (.bound 1) .newest }
  have gapRead x y : ψ.denote η x y ↔ SparseGap_d M f x y :=
    readₛ sparseGap_sat_l M Z.1 ((η.push x).push y) (.bound 2) (.bound 1) .newest
  have chain := ZF.rel_chain_l pairs zf ψ η hw gf (by
    intro x y z _ _ hz xy yz
    have tr := (ord.mem (pos.1 z hz)).transitive y ((gapRead y z).mp yz).1
    have h := (gapRead x y).mp xy
    exact (gapRead x z).mpr ⟨tr x h.1,fun t xt => tr t (h.2 t xt)⟩)
    (fun i j x y ij ix jy => (gapRead x y).mpr ((stepRead i x y).mp (next i j x y ij ix jy)).2.1)
  obtain_dep ⟨R,ran⟩ := ZF.exists_range_of_setFunction zf pairs gf.1 gf.2.1
  have rs : M.MemberSubset R X := fun x hx =>
    ((ran x).mp hx).elim fun _ h => gf.output_mem_of_pairMember h
  have rw : M.MemberSubset R w := fun x hx => pos.1 x (rs x hx)
  obtain_dep ⟨S,sup',law'⟩ := positive_support Z hw fam rw
  have hits (j a : M.Domain) (ja : Entry_d M j a J) : MeetsInf_d M w R a := by
    intro m hm
    obtain_dep ⟨i,hi,mi,t,v,jt,vi⟩ := grid_column_cofinal Z hw grid
      (ji.1.input_mem_of_pairMember ja) hm
    obtain_dep ⟨l,il,hl⟩ := hw.1.2 i hi
    obtain_dep ⟨x,_,ix⟩ := gf.2.2 i hi
    obtain_dep ⟨y,hy,ly⟩ := gf.2.2 l hl
    have step := (stepRead i x y).mp (next i l x y il ix ly)
    exact ⟨y,(ran y).mpr ⟨l,ly⟩,step.2.2 j t v a jt vi ja,
      (ord.mem (pos.1 y hy)).transitive i step.1 m mi⟩
  have newFn : M.IsSetFunctionFromTo pairs J w S := by
    refine ⟨ji.1.1,ji.1.2.1,?_⟩
    intro j hj
    obtain_dep ⟨a,ha,ja⟩ := ji.1.2.2 j hj
    exact ⟨a,(sup' a).mpr ⟨((sup a).mp ha).1,hits j a ja⟩,ja⟩
  refine ⟨R,law'.mpr (not_finite_of_omega_injection Z hw ⟨J,newFn,ji.2⟩),rs,?_⟩
  intro x hx y hy xy t xt
  obtain_dep ⟨i,ix⟩ := (ran x).mp hx
  obtain_dep ⟨j,jy⟩ := (ran y).mp hy
  rcases ord.compare_eq_l Z.1 (gf.input_mem_of_pairMember ix)
      (gf.input_mem_of_pairMember jy) with eq | ij | ji
  · subst j
    exact (KP.mem_irrefl_d kp y ((gf.1.2 i x y ix jy) ▸ xy)).elim
  · exact ((gapRead x y).mp (chain i j x y ij ix jy)).2 t xt
  · have yx := ((gapRead y x).mp (chain j i y x ji jy ix)).1
    exact (KP.mem_irrefl_d kp y ((ord.mem (rw y hy)).transitive x xy y yx)).elim

#print axioms grid_column_cofinal
#print axioms positive_sparse
end Formalizations.MeetingMADNegativeInner
