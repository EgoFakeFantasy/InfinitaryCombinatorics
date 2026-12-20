import InfinitaryCombinatorics.InnerModel.InclusionSentence
import YesMetaZFC.SetTheory.Combinatorics.BinaryAlmostDisjoint
import YesMetaZFC.SetTheory.Combinatorics.Dominating
import YesMetaZFC.SetTheory.Combinatorics.Diagonal
import YesMetaZFC.SetTheory.FunctionRetraction

/-! # Finite selections as a first-order test

An AD family is indexed by κ. Each assignment gives a cutoff function
for every index. A single countable list p can accommodate all selected
rows. In inning n use the first g(n) indices and isolated points. Testing
every cofinal family of such lists allows a small one in the diagonal
argument. In the strong test only the isolated points are used.

The flags s ∈ ω and t ∈ ω designate strong and Menger respectively.
Their complements designate ordinary and Hurewicz. All sequences,
including the list family, belong to the model.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Combinatorics YesMetaZFC.SetTheory.Ideal

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate AdSeq / adSeq_m (w D κ R) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(R,κ,D) ∧
    (∀ i A, Formula.satisfies_orderedPairMem_iff(i,A,R) → Sp_inf_d(w,A)) ∧
    ∀ i j A B, Formula.satisfies_orderedPairMem_iff(i,A,R) →
      Formula.satisfies_orderedPairMem_iff(j,B,R) →
      ¬ Formula.satisfies_extensionalEq_iff_eq(i,j) → Fe_orth_d(w,A,B)⟫

set_predicate SupportList / supportList_m (w κ Y p) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(p,w,κ) ∧
    ∀ i ∈ Y, ∃ n ∈ w, Formula.satisfies_orderedPairMem_iff(n,i,p)⟫

set_predicate SupportBase / supportBase_m (w κ s P) in M using I :=
  ⟪(∃ p ∈ P, ¬ ⊥) ∧
    (∀ p ∈ P, Formula.satisfies_isFunctionFromTo_iff(p,w,κ)) ∧
    (¬ s ∈ w → ∀ Y, Y ⊆ κ → Formula.satisfies_cardinalLessOrEqual_iff(Y,w) →
      ∃ p ∈ P, SupportList(w,κ,Y,p))⟫

set_predicate InTail / inTail_m (R F i n x) in M using I :=
  ⟪∃ A f a, Formula.satisfies_orderedPairMem_iff(i,A,R) ∧
    Formula.satisfies_orderedPairMem_iff(i,f,F) ∧
    Formula.satisfies_orderedPairMem_iff(n,a,f) ∧ x ∈ A ∧ ¬ x ∈ a⟫

set_predicate Caught / caught_m (w R F s p g i n) in M using I :=
  ⟪∃ v x, Formula.satisfies_orderedPairMem_iff(n,v,g) ∧ InTail(R,F,i,n,x) ∧
    (x ∈ v ∨ (¬ s ∈ w ∧ ∃ k ∈ v, ∃ j, Formula.satisfies_orderedPairMem_iff(k,j,p) ∧
      InTail(R,F,j,n,x)))⟫

set_predicate Successful / successful_m (w R F s t p g) in M using I :=
  ⟪∀ i f, Formula.satisfies_orderedPairMem_iff(i,f,F) →
    (t ∈ w → ∃ n ∈ w, Caught(w,R,F,s,p,g,i,n)) ∧
    (¬ t ∈ w → ∃ m ∈ w, ∀ n ∈ w, ¬ n ∈ m → Caught(w,R,F,s,p,g,i,n))⟫

set_predicate StarRows / starRows_m (w N κ R s t) in M using I :=
  ⟪∀ P, SupportBase(w,κ,s,P) → ∀ F, Formula.satisfies_isFunctionFromTo_iff(F,κ,N) →
    ∃ p ∈ P, ∃ g ∈ N, Successful(w,R,F,s,t,p,g)⟫

/-- A strict upper bound on an actual surviving point. -/
set_predicate Reach / reach_m (R F i n b) in M using I :=
  ⟪∃ x ∈ b, InTail(R,F,i,n,x)⟫

set_predicate ReachAll / reachAll_m (R F i h) in M using I :=
  ⟪∀ n b, Formula.satisfies_orderedPairMem_iff(n,b,h) → Reach(R,F,i,n,b)⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w D κ N P R F i n : M.Domain}

theoremₛ reachPoint (hw : M.IsOmega w) (sp : M.IsFunctionSpace I N w w)
    (ad : AdSeq I w D κ R) (fn : M.IsSetFunctionFromTo I F κ N)
    (ik : M.mem i κ) (nw : M.mem n w) :
    ∃ b, M.mem b w ∧ Reach I R F i n b := by
  obtain_dep ⟨A, _, ia⟩ := ad.1.2.2 i ik
  obtain_dep ⟨f, nf, e⟩ := fn.2.2 i ik
  obtain_dep ⟨a, aw, na⟩ := ((sp f).mp nf).2.2 n nw
  obtain ⟨sub, inf⟩ := ad.2.1 i A ia
  have hit : ∃ x, M.mem x A ∧ ¬ M.mem x a := by
    apply Classical.byContradiction
    intro fail
    exact inf ((fe_fin_iff_bound_l I Z hw sub).mpr ⟨a, aw, fun x xA =>
      Classical.byContradiction fun miss => fail ⟨x, xA, miss⟩⟩)
  obtain_dep ⟨x, xa, ge⟩ := hit
  obtain_dep ⟨b, xb, bw⟩ := hw.1.2 x (sub x xa)
  exact ⟨b, bw, x, xb.predecessor_mem, A, f, a, ia, e, na, xa, ge⟩

theoremₛ reachFunction (hw : M.IsOmega w) (sp : M.IsFunctionSpace I N w w)
    (ad : AdSeq I w D κ R) (fn : M.IsSetFunctionFromTo I F κ N)
    (ik : M.mem i κ) : ∃ h, M.mem h N ∧ ReachAll I R F i h := by
  let φ : BinarySchema 3 :=
    ⟨closedₛ reach_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  let ρ : Env M 3 := ⟨Fin.cases R (Fin.cases F (fun _ => i)), fun _ => R⟩
  have read n b : φ.denote ρ n b ↔ Reach I R F i n b := readₛ reach_sat_l I ..
  obtain_dep ⟨h, hf, graph⟩ := ZFC.uniformize_formula_l I C φ ρ (X := w) (Y := w) (by
    intro n nw
    obtain_dep ⟨b, bw, hit⟩ := reachPoint C hw sp ad fn ik nw
    exact ⟨b, bw, (read n b).mpr hit⟩)
  exact ⟨h, (sp h).mpr hf, fun n b e => (read n b).mp (graph n b e)⟩

theoremₛ reachTable (hw : M.IsOmega w) (sp : M.IsFunctionSpace I N w w)
    (ad : AdSeq I w D κ R) (fn : M.IsSetFunctionFromTo I F κ N) :
    ∃ H, M.IsSetFunctionFromTo I H κ N ∧ ∀ i h, M.PairMember I i h H → ReachAll I R F i h := by
  let φ : BinarySchema 2 := ⟨closedₛ reachAll_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let ρ : Env M 2 := ⟨Fin.cases R (fun _ => F), fun _ => R⟩
  have read i h : φ.denote ρ i h ↔ ReachAll I R F i h := readₛ reachAll_sat_l I ..
  obtain_dep ⟨H, hf, graph⟩ := ZFC.uniformize_formula_l I C φ ρ (X := κ) (Y := N) (by
    intro i ik
    obtain_dep ⟨h, nh, hit⟩ := reachFunction C hw sp ad fn ik
    exact ⟨h, nh, (read i h).mpr hit⟩)
  exact ⟨H, hf, fun i h e => (read i h).mp (graph i h e)⟩

end InfinitaryCombinatorics.DoddJensen
