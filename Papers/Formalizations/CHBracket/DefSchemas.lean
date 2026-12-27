import Formalizations.CHBracket.DefConnectives

/-!
# Actual schema instances in the source

Move the one or two distinguished variables to the front. The
remaining parameters are elements of the source and stay fixed
when separation, collection or graph construction is applied.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

namespace InternalPower
variable {W : World} {n m : ℕ}

namespace DefRel

def backup (x : Slot W n) : Val W := Sum.elim (fun _ => W.inhabited.some) id x

theorem unary {P : Vars W 1 → Prop} (h : DefRel W P) :
    ∃ k, ∃ p : Test (k+1), ∃ v : Fin k → Z, (∀ i, v i ∈ W.U) ∧
      ∀ x : Val W, p.eval W (Fin.cons x.val v) ↔ P ![x] := by
  obtain ⟨k,p,v,e⟩ := h
  let σ : Fin k → Fin (k+1) := fun i => Sum.elim (fun _ => 0) (fun _ => i.succ) (v i)
  let a := fun i => (backup (v i)).val
  refine ⟨k,p.sub σ,a,fun i => (backup (v i)).property,fun x => ?_⟩
  have b : Fin.cons x.val a ∘ σ = read ![x] ∘ v := by
    funext i
    cases z : v i with
    | inl j =>
      fin_cases j
      simp only [Function.comp_apply,σ,z]
      rfl
    | inr y =>
      simp only [Function.comp_apply,σ,z,Sum.elim_inr,Fin.cons_succ,a]
      rfl
  change p.eval W (Fin.cons x.val a ∘ σ) ↔ _
  rw [b,e]

theorem binary {P : Vars W 2 → Prop} (h : DefRel W P) :
    ∃ k, ∃ p : Test (k+2), ∃ v : Fin k → Z, (∀ i, v i ∈ W.U) ∧
      ∀ x y : Val W, p.eval W (Fin.cons y.val (Fin.cons x.val v)) ↔ P ![y,x] := by
  obtain ⟨k,p,v,e⟩ := h
  let σ : Fin k → Fin (k+2) :=
    fun i => Sum.elim ![0,1] (fun _ => i.succ.succ) (v i)
  let a := fun i => (backup (v i)).val
  refine ⟨k,p.sub σ,a,fun i => (backup (v i)).property,fun x y => ?_⟩
  have b : Fin.cons y.val (Fin.cons x.val a) ∘ σ = read ![y,x] ∘ v := by
    funext i
    cases z : v i with
    | inl j =>
      fin_cases j <;> simp only [Function.comp_apply,σ,z] <;> rfl
    | inr r =>
      simp only [Function.comp_apply,σ,z,Sum.elim_inr,Fin.cons_succ,a]
      rfl
  change p.eval W (Fin.cons y.val (Fin.cons x.val a) ∘ σ) ↔ _
  rw [b,e]

def input (k : K κ ∈ W.U) (i : Stage κ) : Val W := ⟨_,World.down k (entry i)⟩

theorem sectionSet {P : Vars W 1 → Prop} (h : DefRel W P) (k : K κ ∈ W.U) :
    subsetCode {i | P ![input k i]} ∈ W.U := by
  obtain ⟨_,p,v,a,e⟩ := h.unary
  exact World.section_of k p v a _ fun i => e (input k i)

theorem collect {P : Vars W 2 → Prop} (h : DefRel W P) (k : K κ ∈ W.U)
    (m : ∀ i, ∃ y, P ![y,input k i]) :
    ∃ B ∈ W.U, ∀ i, ∃ y : Val W, y.val ∈ B ∧ P ![y,input k i] := by
  obtain ⟨_,p,v,a,e⟩ := h.binary
  have t : ∀ x ∈ K κ, ∃ y ∈ W.U, p.eval W (Fin.cons y (Fin.cons x v)) := by
    intro x hx
    obtain ⟨i,rfl⟩ := entries.mp hx
    obtain ⟨y,r⟩ := m i
    exact ⟨_,y.property,(e _ _).mpr r⟩
  obtain ⟨B,b,d⟩ := World.collect k p v a t
  refine ⟨B,b,fun i => ?_⟩
  obtain ⟨y,r,g⟩ := d _ (entry i)
  exact ⟨⟨_,World.down b r⟩,r,(e _ _).mp g⟩

theorem graph {P : Vars W 2 → Prop} (h : DefRel W P) (k : K κ ∈ W.U)
    (f : Stage κ → Val W) (t : ∀ i y, P ![y,input k i] ↔ f i = y) :
    graphOn (fun i => (f i).val) ∈ W.U := by
  obtain ⟨_,p,v,a,e⟩ := h.binary
  obtain ⟨B,b,m⟩ := h.collect k fun i => ⟨f i,(t _ _).mpr rfl⟩
  refine World.relation k b p v a ?_
  intro z
  constructor
  · intro hz
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hz
    obtain ⟨y,r,g⟩ := m i
    exact ⟨_,entry i,_,r,congrArg _ (congrArg Subtype.val ((t _ _).mp g)),(e _ _).mpr g⟩
  rintro ⟨x,u,y,w,rfl,g⟩
  obtain ⟨i,rfl⟩ := entries.mp u
  have b' := (e (input k i) ⟨y,World.down b w⟩).mp g
  exact graphOn_iff.mpr (congrArg Subtype.val ((t _ _).mp b'))

end DefRel

end InternalPower

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
