import Formalizations.UniversalNull.FrequencyGrid

/-! Unit interval reals by rational enclosures. At mesh n > 0 the
entry k denotes the closed interval [k/n,(k+1)/n] clipped to [0,1].
Mesh 0 imposes no restriction. Pairwise intersections and addition
are tested on rational points, with arbitrary common finite denominators.
The real and sum predicates make no reference to samples or filters. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
variable {A B R S D V z b F G T x y a d t : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
variable {w U W X Y I J L H K Q P E C i j k l n f g h u v m p q r s : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {o d e N O : M.Domain}
open CantorMass

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate Band_d / band_m (n k D X) in M using K₀ :=
  ⟪(k ∈ n ∨ Formula.satisfies_extensionalEq_iff_eq(k,n)) ∧ atLeast_sat_l(n,k,D,X) ∧
    ∀ l, (l ∈ n ∨ Formula.satisfies_extensionalEq_iff_eq(l,n)) → k ∈ l → atLeast_sat_l(l,n,X,D)⟫

set_predicate UnitReal_d / unitReal_m (w r) in M using K₀ :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(r,w,w) ∧
    ∀ n k m l, entry_sat_l(n,k,r) → entry_sat_l(m,l,r) →
      ∃ D X, finite_sat_l(w,D) ∧ (∃ j, j ∈ D) ∧ X ⊆ D ∧
        Band_d(n,k,D,X) ∧ Band_d(m,l,D,X)⟫

set_predicate RealSum_d / realSum_m (w r s t) in M using K₀ :=
  ⟪∀ n i j k, entry_sat_l(n,i,r) → entry_sat_l(n,j,s) → entry_sat_l(n,k,t) →
    ∃ D X Y W, finite_sat_l(w,D) ∧ (∃ d, d ∈ D) ∧ W ⊆ D ∧
      (∀ a, a ∈ W ↔ a ∈ X ∨ a ∈ Y) ∧ (∀ a ∈ X, a ∉ Y) ∧
      Band_d(n,i,D,X) ∧ Band_d(n,j,D,Y) ∧ Band_d(n,k,D,W)⟫

set_predicate Limit_d / limit_m (w H F x r) in M using K₀ :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(r,w,w) ∧
    ∀ n k, entry_sat_l(n,k,r) → usual_sat_l(H,F,x,n,k)⟫
end

theoremₛ within (hw : M.IsOmega w) (hn : M.mem n w) (cell : Cell_d pairs n k D X) :
    Band_d pairs n k D X := by
  refine ⟨cell.1,cell.2.1,?_⟩
  intro l hl kl
  obtainₛ E,ex := ⟪n × X⟫ using pairs
  obtainₛ C,cd := ⟪l × D⟫ using pairs
  rcases CantorMass.total Z E C with le | ge
  · exact ⟨E,C,ex,cd,le⟩
  have wo := hw.isOrdinal kp
  have lw : M.mem l w := hl.elim (fun h => wo.transitive n hn l h) (fun e => e.symm ▸ hn)
  rcases cell.2.2 l hl ⟨C,E,cd,ex,ge⟩ with lt | rfl
  · exact (KP.mem_irrefl_d kp l ((wo.mem lw).transitive k kl l lt)).elim
  exact (KP.mem_irrefl_d kp l kl).elim

theoremₛ common_trial (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (a : M.mem U H) (b : M.mem V H) :
    ∃ D, M.mem D I ∧ M.mem D U ∧ M.mem D V := by
  obtain_dep ⟨K,kh,ku,kv⟩ := ultra.1.2.2.2 U V a b
  obtain_dep ⟨D,h⟩ := ultra.2.1 K kh
  exact ⟨D,ultra.1.1 K kh D h,ku D h,kv D h⟩

theoremₛ real_limit (hw : M.IsOmega w) (trials : Trials_d pairs w J I L)
    (ultra : FilterZF.Maximal_d (ℳ := M) I H) (lim : Limit_d pairs w H F x r) :
    UnitReal_d pairs w r := by
  refine ⟨lim.1,?_⟩
  intro n k m l nk ml
  obtain_dep ⟨U,hu,first⟩ := lim.2 n k nk
  obtain_dep ⟨V,hv,second⟩ := lim.2 m l ml
  obtain_dep ⟨D,hd,du,dv⟩ := common_trial ultra hu hv
  obtain_dep ⟨X,cx,ax⟩ := first D du
  obtain_dep ⟨Y,cy,ay⟩ := second D dv
  have eq := Z.1.eq_of_same_members X Y fun i => (cx i).trans (cy i).symm
  subst Y
  exact ⟨D,X,(trials.1 D hd).2.1,(trials.1 D hd).2.2,fun i h => ((cx i).mp h).1,
    within Z hw (lim.1.input_mem_of_pairMember nk) ax,within Z hw (lim.1.input_mem_of_pairMember ml) ay⟩

theoremₛ limits_exist (hw : M.IsOmega w) (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (A F : M.Domain) :
    ∃ P f, M.IsFunctionSpace pairs P w w ∧ M.IsSetFunctionFromTo pairs f A P ∧
      ∀ x r, ent x r f → Limit_d pairs w H F x r := by
  obtainₛ P,space := ⟪w ⟶ w⟫ using pairs
  let ρ := (((Definable.nilEnv w).push w).push H).push F
  let φ : BinarySchema 3 := {
    code := closedₛ limit_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read x r : φ.denote ρ x r ↔ Limit_d pairs w H F x r :=
    readₛ limit_sat_l pairs Z.1 ((ρ.push x).push r) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := A) (Y := P) (by
    intro x _
    let η := (((Definable.nilEnv w).push H).push F).push x
    let ψ : BinarySchema 3 := {
      code := closedₛ usual_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
    have spec n k : ψ.denote η n k ↔ Usual_d pairs H F x n k :=
      readₛ usual_sat_l pairs Z.1 ((η.push n).push k) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
    obtain_dep ⟨r,fr,val⟩ := ZFC.uniformize_formula_l pairs Z ψ η (X := w) (Y := w) (by
      intro n hn
      obtain_dep ⟨k,hk,ok⟩ := usual_exists Z hw hn ultra F x
      exact ⟨k,hk,(spec n k).mpr ok⟩)
    exact ⟨r,(space r).mpr fr,(read x r).mpr ⟨fr,fun n k e => (spec n k).mp (val n k e)⟩⟩)
  exact ⟨P,f,space,fn,fun x r e => (read x r).mp (law x r e)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
