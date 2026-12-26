import DiamondPlusCapture

/-! # Jensen's diamond plus and diamond star in L

For each infinite cardinal μ and its successor κ one graph on κ
works for every target. At i the family injects into i. At all
points of one club C the family contains both the target section
and the section of C itself. Dropping the second demand gives
diamond star on the same graph.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.DiamondPlus
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine
open InfinitaryCombinatorics.Jensen.Morass
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Families_d / familiesPlus_m (κ F D) in M using I :=
  ⟪fn0_sat_l(κ,F,D) ∧ ∀ i A, rd_entry0_sat_l(i,A,D) →
    Formula.satisfies_cardinalLessOrEqual_iff(A,i) ∧ ∀ y ∈ A, y ⊆ i⟫

set_predicate Sequence_d / seqPlus_m (κ F D) in M using I :=
  ⟪Families_d(κ,F,D) ∧ ∀ x, x ⊆ κ → ∃ C, Oc_club_d(κ,C) ∧
    ∀ i ∈ C, ∃ A, rd_entry0_sat_l(i,A,D) ∧ Knows_d(i,A,x) ∧ Knows_d(i,A,C)⟫

set_predicate StarSequence_d / seqStar_m (κ F D) in M using I :=
  ⟪Families_d(κ,F,D) ∧ ∀ x, x ⊆ κ → ∃ C, Oc_club_d(κ,C) ∧
    ∀ i ∈ C, ∃ A, rd_entry0_sat_l(i,A,D) ∧ Knows_d(i,A,x)⟫

set_predicate Exists_d / existsPlus_m (κ) in M using I :=
  ⟪∃ P F D, Formula.satisfies_isPowerSet_iff(P,κ) ∧
    Formula.satisfies_isPowerSet_iff(F,P) ∧ Sequence_d(κ,F,D)⟫

set_predicate Star_d / existsStar_m (κ) in M using I :=
  ⟪∃ P F D, Formula.satisfies_isPowerSet_iff(P,κ) ∧
    Formula.satisfies_isPowerSet_iff(F,P) ∧ StarSequence_d(κ,F,D)⟫

set_predicate Law_d / lawPlus_m () in M using I :=
  ⟪∀ ω μ κ, Formula.satisfies_isOmega_iff(ω) → Formula.satisfies_isInfiniteCardinal_iff(ω,μ) →
    hartogs_sat_l(κ,μ) → Exists_d(κ)⟫

set_predicate StarLaw_d / lawStar_m () in M using I :=
  ⟪∀ ω μ κ, Formula.satisfies_isOmega_iff(ω) → Formula.satisfies_isInfiniteCardinal_iff(ω,μ) →
    hartogs_sat_l(κ,μ) → Star_d(κ)⟫

end

def statement : Sentence := ⟨lawPlus_m,lawPlus_m_freeClosed⟩
def starStatement : Sentence := ⟨lawStar_m,lawStar_m_freeClosed⟩

theoremₛ statement_iff (Z : M.Models ZF) :
    M.SatisfiesSentence statement ↔ ∀ ω μ κ, M.IsOmega ω →
      M.IsInfiniteCardinal (pairs Z) ω μ → M.IsHartogsNumber (pairs Z) κ μ →
      Exists_d (pairs Z) κ := by
  rw [Structure.satisfiesSentence_iff]
  have step f := lawPlus_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)
  exact ⟨fun h => (step fun _ => Classical.choice M.nonempty).mp (h _),fun h f => (step f).mpr h⟩

theoremₛ starStatement_iff (Z : M.Models ZF) :
    M.SatisfiesSentence starStatement ↔ ∀ ω μ κ, M.IsOmega ω →
      M.IsInfiniteCardinal (pairs Z) ω μ → M.IsHartogsNumber (pairs Z) κ μ →
      Star_d (pairs Z) κ := by
  rw [Structure.satisfiesSentence_iff]
  have step f := lawStar_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)
  exact ⟨fun h => (step fun _ => Classical.choice M.nonempty).mp (h _),fun h f => (step f).mpr h⟩

theoremₛ Sequence_d.star (a : Sequence_d (pairs Z) κ F D) :
    StarSequence_d (pairs Z) κ F D := by
  refine ⟨a.1,?_⟩
  intro x xk
  obtain ⟨C,c,g⟩ := a.2 _ xk
  refine ⟨C,c,?_⟩
  intro i ic
  obtain ⟨A,e,t,_⟩ := g _ ic
  exact ⟨A,e,t⟩

theoremₛ Exists_d.star (a : Exists_d (pairs Z) κ) : Star_d (pairs Z) κ := by
  obtain ⟨P,F,D,p,f,d⟩ := a
  exact ⟨P,F,D,p,f,d.star⟩

theoremₛ construct (H : M.Models ZFL) (s : Successor (lZF H) ω μ κ) :
    Exists_d (pairs (lZF H)) κ := by
  let Z := lZF H
  have hw := s.base.hw
  have vl := H.2 _ .constructible
  let f := fun _ : FreeVarId => κ
  have all := (vl_sat_l (ZF.modelsKP Z) f).mp
    ((Structure.satisfiesSentence_iff M Axioms.vl_axiom).mp vl f)
  obtainₛ P, pow := ⟪𝒫(κ)⟫
  obtainₛ F, fam := ⟪𝒫(P)⟫
  obtain ⟨D,d,pr⟩ := profiles H s pow fam
  refine ⟨P,F,D,pow,fam,⟨d,fun i A e => (pr _ _ e).width s (d.bound_l e).1⟩,?_⟩
  obtain ⟨_,U,L,l,pu⟩ := layers_cofinal Z hw all P
  obtain ⟨K,arc⟩ := archive_ex l hw
  obtain ⟨B,W,E,src⟩ := arc.row l (.inl rfl)
  have ku := arc.tr _ pu _ ((pow _).mpr (sub_id _))
  have g := arc.good src
  have data : SparseBasis Z ω U B W E := ⟨g.toBasis,g.sparseBase,g.sparseTop⟩
  intro x xk
  have xu := arc.tr _ pu _ ((pow _).mpr xk)
  obtain ⟨p,fp,lab⟩ := label_parameters Z hw κ μ x
  obtain ⟨C,c,read⟩ := data.club s.base (arc.tr _ ku) (lab.sub ku (arc.tr _ ku _ s.below) xu) fp
  refine ⟨C,Square.club_iff.mp c,?_⟩
  intro i ic
  obtain ⟨A,_,e⟩ := d.2.1 i (c.1 _ ic)
  exact ⟨A,e,(pr _ _ e).captures s arc src ku xu fp lab read ic xk⟩

theoremₛ statement_models (H : M.Models ZFL) : M.SatisfiesSentence statement := by
  apply (statement_iff (lZF H)).mpr
  intro ω μ κ hw inf ht
  exact construct H (successor (js_zfc_l (lZF H) (H.2 _ .constructible)) hw inf ht)

theoremₛ starStatement_models (H : M.Models ZFL) : M.SatisfiesSentence starStatement := by
  apply (starStatement_iff (lZF H)).mpr
  intro ω μ κ hw inf ht
  exact ((statement_iff (lZF H)).mp (statement_models H) ω μ κ hw inf ht).star

theoremₛ statement_derives : Derives ZFL statement :=
  of_models (.zf .extensionality) fun _ => statement_models

theoremₛ statement_in_L_derives : Derives ZF (Thinning.inL statement) :=
  Square.in_L _ fun _ => statement_models

theoremₛ starStatement_derives : Derives ZFL starStatement :=
  of_models (.zf .extensionality) fun _ => starStatement_models

theoremₛ starStatement_in_L_derives : Derives ZF (Thinning.inL starStatement) :=
  Square.in_L _ fun _ => starStatement_models

end InfinitaryCombinatorics.Jensen.DiamondPlus
