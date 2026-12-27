import Formalizations.CHBracket.RelativeChoice

/-!
# The internal sequence of rows of a relation

A table need not itself be a subset of the square. Only the indicated
rectangle is read. The range of the resulting function is collected
before applying weak amenability.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

variable {S : Structure.{1}} {κ U D : S.Domain}

set_predicate Fiber_d / fiber_m (B R i A) in S :=
  ⟪∀ x, x ∈ A ↔ x ∈ B ∧ rd_entry0_sat_l(i,x,R)⟫

def fiberCode : BinarySchema 2 where
  code := closedₛ[fiber_m_freeClosed _ _ _ _ rfl rfl rfl rfl]
    fiber_m (.bound 2) (.bound 3) (.bound 1) .newest

theorem fiber_reads (e : Extensional S) (B R i A : S.Domain) :
    fiberCode.denote (⟨![B,R],fun _ => B⟩ : Env S 2) i A ↔ Fiber_d (S := S) B R i A := by
  simp only [fiberCode,BinarySchema.denote_iff,Definitional.ClosedFormula.erase_of_open]
  exact fiber_sat_l e _ _ _ _ _

namespace Frame
variable (W : Frame (S := S) κ)

theorem sequence_graph {n} (p : BinarySchema n) (ρ : Env W.X n) (A : W.X.Domain)
    (h : ∀ x, W.X.mem x A → ∃ y, p.denote ρ x y) :
    ∃ g, S.mem g W.U ∧ Sequence_d S A.val g ∧
      ∀ (x y : S.Domain), Rd_entry_d x y g → ∃ i j : W.X.Domain,
        i.val = x ∧ j.val = y ∧ p.denote ρ i j := by
  obtain ⟨B,g,f,t⟩ := W.skolem p ρ A h
  have e := (W.function_iff A B g).mp f
  refine ⟨_,g.property,(sequence e).1,fun x y r => ?_⟩
  obtain ⟨b,c⟩ := e.bound_l r
  let i : W.X.Domain := ⟨_,W.down A.property b⟩
  let j : W.X.Domain := ⟨_,W.down B.property c⟩
  exact ⟨i,j,rfl,rfl,t _ _ ((W.entry_iff i j g).mpr r)⟩

theorem rows {I R B} (i : S.mem I W.U) (b : S.mem B W.U) (r : S.mem R W.U) :
    ∃ g, S.mem g W.U ∧ Sequence_d S I g ∧
      ∀ x A, Rd_entry_d x A g → Fiber_d (S := S) B R x A := by
  let d : W.X.Domain := ⟨_,b⟩
  let f : W.X.Domain := ⟨_,r⟩
  let l : W.X.Domain := ⟨_,i⟩
  let ρ : Env W.X 2 := ⟨![d,f],fun _ => d⟩
  have K := W.base
  have sep : Sep_schema_d W.X := W.separation
  have total (x) (_ : W.X.mem x l) : ∃ y, fiberCode.denote ρ x y := by
    obtainₛ y, h := ⟪u ∈ d | Rd_entry_d(x,u,f)⟫ via sep
    exact ⟨_,(fiber_reads K.1 d f x y).mpr h⟩
  obtain ⟨g,m,t,h⟩ := W.sequence_graph fiberCode ρ l total
  refine ⟨_,m,t,?_⟩
  intro x A e
  obtain ⟨a,c,rfl,rfl,q⟩ := h x A e
  have u := (fiber_reads K.1 d f a c).mp q
  intro z
  constructor
  · intro w
    let v : W.X.Domain := ⟨_,W.down c.property w⟩
    obtain ⟨s,k⟩ := (u v).mp w
    exact ⟨s,(W.entry_iff _ _ _).mp k⟩
  rintro ⟨w,j⟩
  let v : W.X.Domain := ⟨_,W.down b w⟩
  exact (u v).mpr ⟨w,(W.entry_iff a v f).mpr j⟩

end Frame
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
