import ClassicalIteration

/-! A finite sequence and a finite set of promises. Each newly
adjoined graph pair must honour all earlier promises. The test for
an individual graph pair does not depend on the surrounding stem,
so the extension order is transitive without any absoluteness lemma. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Stem

/- The digit alphabet is contained in P(ω), both for natural
digits and for finite slots. The pool includes all possible
stems and side families. The test below separates the actual ones. -/
variable (I : kpair_convention_l.Interpretation M) in
set_predicate Pool_d / pool_m (ω B) in M using I :=
  ⟪∃ Y W P Q, Formula.satisfies_isPowerSet_iff(Y,ω) ∧
    Formula.satisfies_isCartesianProduct_iff(W,ω,Y) ∧
    Formula.satisfies_isPowerSet_iff(P,W) ∧ Formula.satisfies_isPowerSet_iff(Q,P) ∧
    Formula.satisfies_isCartesianProduct_iff(B,P,Q)⟫

theoremₛ pool (ω : M.Domain) : ∃ B, Pool_d pairs ω B := by
  obtainₛ Y, hy := ⟪𝒫(ω)⟫
  obtainₛ W, hw := ⟪ω × Y⟫ using pairs
  obtainₛ P, hp := ⟪𝒫(W)⟫
  obtainₛ Q, hq := ⟪𝒫(P)⟫
  obtainₛ B, hb := ⟪P × Q⟫ using pairs
  exact ⟨B, Y, W, P, Q, hy, hw, hp, hq, hb⟩

theoremₛ pool_unique {ω B B'} (p : Pool_d pairs ω B) (q : Pool_d pairs ω B') : B = B' := by
  obtain_dep ⟨Y, W, P, Q, y, w, u, v, b⟩ := p
  obtain_dep ⟨Y', W', P', Q', y', w', u', v', b'⟩ := q
  have ey := Z.1.eq_of_same_members Y Y' fun i => (y i).trans (y' i).symm
  subst Y'
  have ew := Z.1.eq_of_same_members W W' fun i => (w i).trans (w' i).symm
  subst W'
  have ep := Z.1.eq_of_same_members P P' fun i => (u i).trans (u' i).symm
  subst P'
  have eq := Z.1.eq_of_same_members Q Q' fun i => (v i).trans (v' i).symm
  subst Q'
  exact Z.1.eq_of_same_members _ _ fun i => (b i).trans (b' i).symm

variable (C R : BinarySchema 1)

variable (hE : Extensional M) in
set_predicate Valid_d / valid_m (ω p) in M using hE, C :=
  ⟪∃ s F, kpair_sat_l(p,s,F) ∧ binary_pred_anchor_l(rowₛ[ω],s,F,ω)⟫

variable (hE : Extensional M) in
set_predicate Extends_d / extends_m (ω p q) in M using hE, R :=
  ⟪∃ s F t G, kpair_sat_l(p,s,F) ∧ kpair_sat_l(q,t,G) ∧ t ⊆ s ∧ G ⊆ F ∧
    ∀ x ∈ s, x ∈ t ∨ ∀ f ∈ G, binary_pred_anchor_l(rowₛ[ω],x,f,ω)⟫

variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate Order_d / order_m (ω A T b) in M using I, hE :=
  ⟪∃ B, Pool_d(ω,B) ∧ (∀ p, p ∈ A ↔ p ∈ B ∧ valid_sat_l[C] (ω,p)) ∧
    (∀ v ∈ T, ∃ p q, kpair_sat_l(v,p,q)) ∧
    (∀ p q, entry_sat_l(p,q,T) ↔ p ∈ A ∧ q ∈ A ∧ extends_sat_l[R] (ω,p,q)) ∧
    (∃ o, Formula.satisfies_isEmpty_iff(o) ∧ kpair_sat_l(b,o,o))⟫

noncomputable def formula : UnarySchema 2 := {
  code := closedₛ .existsE (.conj (Formula.isOmega .newest)
    (order_m C R .newest (.bound 2) (.bound 3) (.bound 1))) }

theoremₛ formula_iff (η : Env M 3) :
    Formula.satisfies η (formula C R).code.erase ↔
      ∃ ω, M.IsOmega ω ∧ Order_d C R pairs ω (η.bound 1) (η.bound 2) (η.bound 0) := by
  simp only [formula, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_isOmega_iff, order_sat_l C R pairs Z.1]
  rfl

theoremₛ make (ω : M.Domain) : ∃ A T b, Order_d C R pairs ω A T b := by
  obtain_dep ⟨B, bound⟩ := pool Z ω
  obtainₛ A, mem := ⟪p ∈ B | valid_sat_l[C] (ω,p)⟫
  obtainₛ T, graph, edge := ⟪p,q ∈ A | extends_sat_l[R] (ω,p,q)⟫ using pairs
  obtainₛ o, empty := ⟪∅[M]⟫
  obtain_dep ⟨b, top⟩ := (pairs).total o o
  exact ⟨A, T, b, B, bound, mem, graph.1, edge, o, empty, top⟩

theoremₛ description : Definable.Description.{u} (formula C R) := by
  constructor
  · intro N nz η
    obtainₛ ω, hw := ⟪ωₛ[N]⟫
    obtain_dep ⟨A, T, b, pos⟩ := make nz C R ω
    exact ⟨T, A, b, (formula_iff nz C R _).mpr ⟨ω, hw, pos⟩⟩
  intro N nz η η' h h'
  obtain_dep ⟨ω, hw, B, bp, mem, graph, edge, o, empty, top⟩ := (formula_iff nz C R η).mp h
  obtain_dep ⟨w, hw', B', bp', mem', graph', edge', o', empty', top'⟩ :=
    (formula_iff nz C R η').mp h'
  have same := Structure.IsOmega.eq_l nz.1 hw hw'
  subst w
  have eb := pool_unique nz bp bp'
  subst B'
  have eo := nz.1.eq_of_same_members o o' fun i => iff_of_false (empty i) (empty' i)
  subst o'
  have ac := nz.1.eq_of_same_members _ _ (fun p => (mem p).trans (mem' p).symm)
  rw [ac] at edge
  exact ⟨entry_ext_l N nz.1 graph graph' (fun p q => (edge p q).trans (edge' p q).symm), ac,
    kpair_unique_l N nz.1 top top'⟩

def Base : Prop := ∀ (N : Structure.{u}), N.Models ZFC → ∀ ω o, N.IsOmega ω →
  (∀ x, ¬ N.mem x o) →
  C.denote (⟨Surface.sp_cons ω Fin.elim0, fun _ => ω⟩ : Env N 1) o o

theoremₛ ordered (base : Base.{u} C) : Definable.Ordered.{u} (formula C R) := by
  refine ⟨(description C R).defines, ?_⟩
  intro N nz η h
  obtain_dep ⟨ω, hw, B, bound, mem, _, edge, o, empty, top⟩ := (formula_iff nz C R η).mp h
  obtain_dep ⟨_, _, _, _, _, _, hp, hq, product⟩ := bound
  have ht := (mem (η.bound 0)).mpr ⟨(product _).mpr
    ⟨o, (hp o).mpr (fun x hx => (empty x hx).elim), o,
      (hq o).mpr (fun x hx => (empty x hx).elim), top⟩, o, o, top, base N nz ω o hw empty⟩
  refine ⟨⟨?_, ?_⟩, ht, ?_⟩
  · intro p hp
    obtain_dep ⟨s, F, ps, _⟩ := ((mem p).mp hp).2
    exact (edge p p).mpr ⟨hp, hp, s, F, s, F, ps, ps, fun _ h => h, fun _ h => h,
      fun _ h => Or.inl h⟩
  · intro p q r hp _ hr pq qr
    obtain_dep ⟨_, _, s, F, t, G, ps, qt, ts, GF, st⟩ := (edge p q).mp pq
    obtain_dep ⟨_, _, t', G', u, H, qt', ru, ut, HG, tu⟩ := (edge q r).mp qr
    obtain ⟨rfl, rfl⟩ := kpair_injective_l N qt qt'
    refine (edge p r).mpr ⟨hp, hr, s, F, u, H, ps, ru, fun x hx => ts x (ut x hx),
      fun x hx => GF x (HG x hx), fun x hx => ?_⟩
    exact (st x hx).elim (tu x) (fun obey => Or.inr (fun f hf => obey f (HG f hf)))
  · intro p hp
    obtain_dep ⟨s, F, ps, _⟩ := ((mem p).mp hp).2
    exact (edge p _).mpr ⟨hp, ht, s, F, o, o, ps, top, fun x hx => (empty x hx).elim,
      fun x hx => (empty x hx).elim, fun _ _ => Or.inr (fun x hx => (empty x hx).elim)⟩

end Stem
end InfinitaryCombinatorics.CountableSupport
