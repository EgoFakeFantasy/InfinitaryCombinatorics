import MorassHullCollapse

/-! # Club many collapses in a single archive in L

Choose the source level above any requested set K, before taking a
finite parameter p. Its archive records the actual levels and their
schedules. For each p containing κ we obtain club many collapses,
all into strictly earlier levels of size below κ.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate ClubCharts_d / clubCharts_m () in M using I :=
  ⟪∀ ω κ K, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) →
    ∃ A U L B W E, K ∈ U ∧ κ ∈ U ∧ Level_d(A,U,L,B,W,E) ∧
      (∀ V N D R F, Level_d(A,V,N,D,R,F) ↔ Node_d(ω,U,V,N,D,R,F)) ∧
      ∀ p, Finite_d(ω,p) → Incl_d(p,U) → κ ∈ p →
        ∃ C, Oc_club_d(κ,C) ∧
          (∀ i, i ∈ C ↔ i ∈ κ ∧ Formula.satisfies_isLimitOrdinal_iff(i) ∧ Fix_d(B,E,κ,p,i)) ∧
          ∀ i ∈ C, HullChart_d(ω,κ,A,U,L,B,E,p,i)⟫

def clubCharts : Sentence := ⟨clubCharts_m,clubCharts_m_freeClosed⟩

theoremₛ clubCharts_models (H : M.Models ZFL) : M.SatisfiesSentence clubCharts := by
  let Z := lZF H
  have vl := H.2 _ .constructible
  rw [Structure.satisfiesSentence_iff]
  intro f
  have all := (vl_sat_l (ZF.modelsKP Z) f).mp
    ((Structure.satisfiesSentence_iff M Axioms.vl_axiom).mp vl f)
  apply (clubCharts_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ K hw wk reg
  have base : Base Z ω κ := ⟨js_zfc_l Z vl,hw,wk,reg⟩
  obtainₛ T, pair := ⟪{κ,K}⟫
  obtain ⟨_,U,L,l,tu⟩ := layers_cofinal Z hw all T
  obtain ⟨A,arc⟩ := archive_ex l hw
  obtain ⟨B,W,E,src⟩ := arc.row l (.inl rfl)
  have ku := arc.tr _ tu _ ((pair _).mpr (.inl rfl))
  refine ⟨A,U,L,B,W,E,arc.tr _ tu _ ((pair _).mpr (.inr rfl)),ku,src,
    fun _ _ _ _ _ => arc.read,?_⟩
  intro p fp pu kp
  have g := arc.good src
  have data : SparseBasis Z ω U B W E := ⟨g.toBasis,g.sparseBase,g.sparseTop⟩
  obtain ⟨C,club,read⟩ := data.club base (arc.tr _ ku) pu fp
  refine ⟨C,Square.club_iff.mp club,read,?_⟩
  intro i ic
  obtain ⟨ik,lim,fix⟩ := (read i).mp ic
  exact archived_chart base arc.hierarchy src ku pu kp fp ik lim fix

theoremₛ clubCharts_derives : Derives ZFL clubCharts :=
  of_models (.zf .extensionality) fun _ => clubCharts_models

theoremₛ clubCharts_in_L_derives : Derives ZF (inL clubCharts) :=
  in_L _ fun _ => clubCharts_models

end InfinitaryCombinatorics.Jensen.Morass
