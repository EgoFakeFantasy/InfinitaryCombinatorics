import InfinitaryCombinatorics.Forcing.Boolean.Domination

/-! Both directions of the Boolean estimates. Upper bounds supply internal
families. Lower bounds apply to every family injecting into an indexed set,
including those with no enumeration in the ground universe. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

open Cardinal

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate BelowDom_d / belowDom_m (w A) in M using I :=
  ⟪∀ X, Formula.satisfies_cardinalLessOrEqual_iff(X,A) →
    (∀ f ∈ X, Formula.satisfies_isFunctionFromTo_iff(f,w,w)) →
    ∃ g, Formula.satisfies_isFunctionFromTo_iff(g,w,w) ∧ ∀ f ∈ X, ¬ leStar_sat_l(w,g,f)⟫

set_predicate BelowBound_d / belowBound_m (w A) in M using I :=
  ⟪∀ X, Formula.satisfies_cardinalLessOrEqual_iff(X,A) →
    (∀ f ∈ X, Formula.satisfies_isFunctionFromTo_iff(f,w,w)) →
    ∃ g, Formula.satisfies_isFunctionFromTo_iff(g,w,w) ∧ ∀ f ∈ X, leStar_sat_l(w,f,g)⟫

end

namespace Point
variable (U : Point B) {κ : Cardinal} {J : Type}

theorem graph_family (v : J → ℕ → ℕ → B) (hv : ∀ j, PartitionName (v j)) :
    ∀ f, U.model.mem f (U.proj (family (fun j => graph (v j)))) →
      U.model.IsSetFunctionFromTo U.pairs f (U.proj naturals) (U.proj naturals) := by
  have r := Reads.allOf (fun j => graph (v j)) (p := functionRegion)
    (R := fun V f => V.model.IsSetFunctionFromTo V.pairs f (V.proj naturals) (V.proj naturals))
    function_reads
  exact (r U).mp (U.mono U.top (le_iInf fun j =>
    le_of_points fun V _ => (function_reads _ V).mpr (V.graph_function (hv j))))

theorem dominating_family
    (h : DominatingValue PartitionName PartitionName (leStar (B := B)) κ) :
    ∃ (J : Type) (g : J → Name B), #J ≤ κ ∧
      Dominating_d U.pairs (U.proj naturals) (U.proj (family g)) := by
  obtain ⟨F,size,valid,covers⟩ := h.1
  let g : F → Name B := fun j => graph j.val
  refine ⟨F,g,size,U.graph_family (fun j : F => j.val) (fun j => valid _ j.property),?_⟩
  intro a ha
  obtain ⟨x,rfl⟩ := U.onto a
  rw [U.function_eq x ha]
  let y := graph (completeRows x)
  have r := Reads.someOf g (p := fun t => leStar (rows y) (rows t))
    (R := fun V t => LeStar_d V.pairs (V.proj naturals) (V.proj y) t) (fun t => leStar_reads y t)
  apply (r U).mp
  apply U.mono U.top
  rw [← covers _ (complete_partition x)]
  refine iSup_le fun s => iSup_le fun hs => le_iSup_of_le (⟨s,hs⟩ : F) ?_
  simp [g,y,rows_graph]

theorem unbounded_family
    (h : BoundingValue PartitionName PartitionName (leStar (B := B)) κ) :
    ∃ (J : Type) (g : J → Name B), #J ≤ κ ∧
      Unbounded_d U.pairs (U.proj naturals) (U.proj (family g)) := by
  obtain ⟨F,size,valid,escapes⟩ := h.1
  let g : F → Name B := fun j => graph j.val
  refine ⟨F,g,size,U.graph_family (fun j : F => j.val) (fun j => valid _ j.property),?_⟩
  intro a ha
  obtain ⟨x,rfl⟩ := U.onto a
  rw [U.function_eq x ha]
  let y := graph (completeRows x)
  have r := Reads.someOf g (p := fun t => (leStar (rows t) (rows y))ᶜ)
    (R := fun V t => ¬ LeStar_d V.pairs (V.proj naturals) t (V.proj y))
    (fun t => (leStar_reads t y).neg)
  apply (r U).mp
  apply U.mono U.top
  have e := congrArg (fun b : B => bᶜ) (escapes _ (complete_partition x))
  simp only [compl_iInf, compl_bot] at e
  rw [← e]
  refine iSup_le fun s => iSup_le fun hs => le_iSup_of_le (⟨s,hs⟩ : F) ?_
  simp [g,y,rows_graph]

private theorem transfer_small {X : U.model.Domain}
    (valid : ∀ f, U.model.mem f X →
      U.model.IsSetFunctionFromTo U.pairs f (U.proj naturals) (U.proj naturals))
    {p : Name B → B} {R : (V : Point B) → V.model.Domain → Prop}
    (read : ∀ x, Reads (p x) (fun V => R V (V.proj x)))
    (t : J → Name B) (cover : U.model.MemberSubset X (U.proj (family t)))
    (h : ∀ j, p (graph (completeRows (t j))) = ⊤) :
    ∀ f, U.model.mem f X → R U f := by
  have r := Reads.allOf t (p := fun x => functionRegion x ⇨ p x)
    (R := fun V x => V.model.IsSetFunctionFromTo V.pairs x (V.proj naturals) (V.proj naturals) →
      R V x) (fun x => (function_reads x).imp (read x))
  have all : U.holds (⨅ j, functionRegion (t j) ⇨ p (t j)) := by
    refine U.mono U.top (le_iInf fun j => le_of_points fun V _ => ?_)
    rw [V.imp]
    intro hf
    apply (read _ V).mpr
    rw [V.function_eq _ ((function_reads _ V).mp hf)]
    exact (read _ V).mp (by rw [h]; exact V.top)
  exact fun f hf => (r U).mp all f (cover f hf) (valid f hf)

theorem below_dom
    (h : DominatingValue PartitionName PartitionName (leStar (B := B)) κ)
    (g : J → Name B) (size : #J < κ) :
    BelowDom_d U.pairs (U.proj naturals) (U.proj (family g)) := by
  intro X small valid
  obtain ⟨t,cover⟩ := U.small_cover X g small
  obtain ⟨v,hv,esc⟩ := h.2 J size (fun j => completeRows (t j)) (fun j => complete_partition _)
  refine ⟨_, U.graph_function hv, U.transfer_small valid
    (p := fun x => (leStar (rows (graph v)) (rows x))ᶜ)
    (R := fun V x => ¬ LeStar_d V.pairs (V.proj naturals) (V.proj (graph v)) x)
    (fun x => (leStar_reads _ x).neg) t cover ?_⟩
  intro j
  rw [rows_graph, rows_graph, esc j, compl_bot]

theorem below_bound
    (h : BoundingValue PartitionName PartitionName (leStar (B := B)) κ)
    (g : J → Name B) (size : #J < κ) :
    BelowBound_d U.pairs (U.proj naturals) (U.proj (family g)) := by
  intro X small valid
  obtain ⟨t,cover⟩ := U.small_cover X g small
  obtain ⟨v,hv,bnd⟩ := h.2 J size (fun j => completeRows (t j)) (fun j => complete_partition _)
  refine ⟨_, U.graph_function hv, U.transfer_small valid
    (p := fun x => leStar (rows x) (rows (graph v)))
    (R := fun V x => LeStar_d V.pairs (V.proj naturals) x (V.proj (graph v)))
    (fun x => leStar_reads x _) t cover ?_⟩
  intro j
  rw [rows_graph, rows_graph, bnd j]

end Point
end InfinitaryCombinatorics.Forcing.Boolean
