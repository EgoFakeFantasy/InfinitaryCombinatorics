import DominatingCofinality
import YesMetaZFC.SetTheory.Combinatorics.IntervalGrowth

/-! Thinning an arbitrary infinite set using the existing spaced endpoints. -/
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
variable (M : SetTheory.Structure.{u})
set_predicate Jump_d / jump_m (f x y) in M :=
  ⟪x ∈ y ∧ ∀ b, entry_sat_l(x,b,f) → b ∈ y⟫

set_predicate Sparse_d / sparse_m (f A) in M :=
  ⟪∀ x ∈ A, ∀ y ∈ A, x ∈ y → Jump_d(f,x,y)⟫
end

/-- For arbitrary f and infinite X, choose g(n) ∈ X above n and f(n).
Apply the splitting construction to g. At successive endpoints s < t,
we get f(g(s)) < g(g(s)) < t < g(t). -/
theoremₛ sparse_refinement (hw : M.IsOmega w) {f} (ff : M.IsSetFunctionFromTo pairs f w w)
    (big : Sp_inf_d pairs w X) :
    ∃ A, M.MemberSubset A X ∧ Sp_inf_d pairs w A ∧ Sparse_d M f A := by
  have ord := hw.isOrdinal kp
  have co := (infinite_iff Z hw big.1).mp big.2
  let ρ := (Definable.nilEnv w).push f
  let φ : BinarySchema 1 := {
    code := closedₛ jump_m (.bound 2) (.bound 1) .newest }
  have rel x y : φ.denote ρ x y ↔ Jump_d M f x y :=
    readₛ jump_sat_l M Z.1 ((ρ.push x).push y)
      (.bound 2) (.bound 1) .newest
  obtain_dep ⟨g,fg,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := X) (by
    intro x hx
    obtain_dep ⟨b,hb,xb⟩ := ff.2.2 x hx
    obtain_dep ⟨m,hm,xm,bm⟩ := above_two Z hw hx hb
    obtain_dep ⟨y,hy,my⟩ := co m hm
    have tr := (ord.mem (big.1 y hy)).transitive m my
    exact ⟨y,hy,(rel x y).mpr ⟨tr _ xm,fun c xc => (ff.1.2 x b c xb xc) ▸ tr _ bm⟩⟩)
  have jump x y (xy : M.PairMember pairs x y g) := (rel x y).mp (law x y xy)
  have gg := fg.mono_target_l pairs big.1
  obtain_dep ⟨S,seq,large,gap⟩ := spaced Z hw gg
  obtain_dep ⟨G,fn,comp⟩ := ZF.exists_compositionFunction zf pairs seq fg
  obtainₛ A, ran := ⟪ranₛ(G)⟫
  have sub : M.MemberSubset A X := fun a ha =>
    ((ran a).mp ha).elim fun _ h => fn.output_mem_of_pairMember h
  have aw : M.MemberSubset A w := fun a ha => big.1 a (sub a ha)
  refine ⟨A,sub,⟨aw,(infinite_iff Z hw aw).mpr ?_⟩,?_⟩
  · intro n hn
    obtain_dep ⟨i,x,ix,nx⟩ := large n hn
    obtain_dep ⟨a,ha,xa⟩ := fg.2.2 x (seq.output_mem_of_pairMember ix)
    exact ⟨a,(ran a).mpr ⟨i,(comp i a).mpr ⟨seq.input_mem_of_pairMember ix,x,ix,xa⟩⟩,
      (ord.mem (big.1 a ha)).transitive x (jump x a xa).1 n nx⟩
  intro a ha b hb ab
  obtain_dep ⟨i,ia⟩ := (ran a).mp ha
  obtain_dep ⟨j,jb⟩ := (ran b).mp hb
  obtain_dep ⟨hi,x,ix,xa⟩ := (comp i a).mp ia
  obtain_dep ⟨hj,y,jy,yb⟩ := (comp j b).mp jb
  have tb := (ord.mem (aw b hb)).transitive y (jump y b yb).1
  rcases ord.compare_eq_l Z.1 hi hj with eq | ij | ji
  · subst j
    exact (KP.mem_irrefl_d kp b ((fn.1.2 i a b ia jb) ▸ ab)).elim
  · obtain_dep ⟨u,hu,au⟩ := gg.2.2 a (aw a ha)
    have ub := tb u (((gap i j x y ij ix jy).2 a xa).2 u au)
    exact ⟨ab,fun c ac => (ord.mem (aw b hb)).transitive u ub c ((jump a u au).2 c ac)⟩
  have bx := ((gap j i y x ji jy ix).2 b yb).1
  have ba := (ord.mem (aw a ha)).transitive x (jump x a xa).1 b bx
  exact (KP.mem_irrefl_d kp b ((ord.mem (aw b hb)).transitive a ab b ba)).elim

end Characteristics

end InfinitaryCombinatorics.CountableSupport
