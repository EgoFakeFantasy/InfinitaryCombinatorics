import Formalizations.UniversalNull.ReturnEvent
import Formalizations.UniversalNull.ProductIdentity

/-! Equivariant completeness suffices at limits. In a relative
product the extra fixed factor can be retained in every witness. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative

variable {D M A W : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra A]
    [CompleteBooleanAlgebra D] [CompleteBooleanAlgebra W]
    {ι : Type} [Fintype ι] (μ : Measure Input) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem return_mask (α : Dynamics A) (q w : A) (L : Set Input) (c : ι → Cell)
    (fix : ∀ g, Inside L g → α.map g w = w) :
    returnEvent μ α (q ⊓ w) L c = returnEvent μ α q L c ⊓ base _ A w := by
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  refine Eventually.of_forall fun p => propext ?_
  change (∃ᶠ d in atTop, ∃ g, Sends L c d p.2 g ∧ p.1 (α.map g (q ⊓ w))) ↔
    (∃ᶠ d in atTop, ∃ g, Sends L c d p.2 g ∧ p.1 (α.map g q)) ∧ p.1 w
  have e (d g) (s : Sends L c d p.2 g) :
      p.1 (α.map g (q ⊓ w)) ↔ p.1 (α.map g q) ∧ p.1 w := by
    rw [InfHomClass.map_inf,fix _ s.1,InfHomClass.map_inf]
    rfl
  constructor
  · intro h
    obtain ⟨d,g,s,x⟩ := h.exists
    refine ⟨h.mono ?_,((e d g s).mp x).2⟩
    rintro k ⟨f,t,y⟩
    exact ⟨f,t,((e k f t).mp y).1⟩
  rintro ⟨h,x⟩
  apply h.mono
  rintro k ⟨f,t,y⟩
  exact ⟨f,t,(e k f t).mpr ⟨y,x⟩⟩

omit [IsProbabilityMeasure μ] in
theorem return_below (α : Dynamics A) {q w : A} (h : q ≤ w) (L : Set Input) (c : ι → Cell)
    (fix : ∀ g, Inside L g → α.map g w = w) :
    returnEvent μ α q L c ≤ base _ A w := by
  have eq := return_mask μ α q w L c fix
  rw [inf_eq_left.mpr h] at eq
  exact eq.le.trans inf_le_right

theorem compression_product {f : CompleteLatticeHom D A} {g : CompleteLatticeHom D W}
    (c : Columns f g) (α : Dynamics A) (β : Dynamics (ProductBA f g))
    (comm : ∀ k y, c.left (α.map k y) = β.map k (c.left y))
    (fix : ∀ k t, β.map k (c.right t) = c.right t)
    (old : ∀ k d, α.map k (f d) = f d)
    (h : Compresses μ α) : Compresses μ β := by
  intro L reg v nv ε pos
  obtain ⟨a,t,ne,le,sub⟩ := narrow_rectangle c v nv
  obtain ⟨n,d,hd,sd,loss,ok⟩ := h L reg a ne ε pos
  refine ⟨n,d,hd,sd,loss,?_⟩
  intro no
  have eq := bot_unique ((return_mono μ β sub (Subset.rfl (s := L)) d).trans no.le)
  rw [return_mask μ β _ _ _ _ (fun k _ => fix k t),← return_lift μ α β c.left comm] at eq
  let p : Extension (copies μ (n+1)) A := returnEvent μ α a L d
  have le' : p ≤ extend (copies μ (n+1)) A (f (project g t)) :=
    return_below μ α le L d (fun k _ => old k _)
  have z := (input_rectangles (μ := copies μ (n+1)) c p t).mp eq
  rw [inf_eq_left.mpr le'] at z
  exact ok z

theorem compression_limit {κ : Type*} {B : κ → Type u}
    [∀ j, CompleteBooleanAlgebra (B j)] (α : ∀ j, Dynamics (B j)) (β : Dynamics M)
    (i : ∀ j, CompleteLatticeHom (B j) M) (inj : ∀ j, Function.Injective (i j))
    (comm : ∀ j g y, i j ((α j).map g y) = β.map g (i j y))
    (dense : ∀ v : M, v ≠ ⊥ → ∃ j q, q ≠ ⊥ ∧ i j q ≤ v)
    (h : ∀ j, Compresses μ (α j)) : Compresses μ β := by
  intro L reg v nv ε pos
  obtain ⟨j,q,nq,le⟩ := dense v nv
  obtain ⟨n,c,hc,sc,loss,ok⟩ := h j L reg q nq ε pos
  refine ⟨n,c,hc,sc,loss,?_⟩
  intro no
  have z := bot_unique ((return_mono μ β le (Subset.rfl (s := L)) c).trans no.le)
  rw [← return_lift μ (α j) β (i j) (comm j)] at z
  apply ok
  apply (cuts_injective (copies μ (n+1)) (i j) (inj j))
  rw [BotHomClass.map_bot]
  exact z

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
