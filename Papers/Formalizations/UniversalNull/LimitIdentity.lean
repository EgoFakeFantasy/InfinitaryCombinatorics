import Formalizations.UniversalNull.StateCoherence
import Formalizations.UniversalNull.NameLimit
import Formalizations.UniversalNull.RegularSupport

/-! State transport and the two reading identities at a continuous
limit. Only the source column of the identity needs a dense union.
There is no density requirement on the full random extension. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open MeasurableSpace MassOp

variable {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {A M S : ι → Type u} [∀ i, CompleteBooleanAlgebra (A i)]
    [∀ i, CompleteBooleanAlgebra (M i)] [∀ i, CompleteBooleanAlgebra (S i)]
    {B N W : Type u} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra N]
    [CompleteBooleanAlgebra W]
    (a : ∀ i, CompleteLatticeHom (A i) B) (m : ∀ i, CompleteLatticeHom (M i) N)
    {p : ∀ i, Point (M i) → A i → ℝ≥0∞} {r : ∀ i, A i → M i}
    {q : Point N → B → ℝ≥0∞} {s : B → N}

theorem limit_state (inj : ∀ i, Function.Injective (a i))
    (hp : ∀ i, StrictName (r i) (p i))
    (agree : ∀ i j, i ≤ j → ∀ d, ∃ e, a j e = a i d ∧
      ∀ᶠ x in residual (Point N), p j (stonePull (m j).toBoundedLatticeHom x) e =
        p i (stonePull (m i).toBoundedLatticeHom x) d) :
    ∃ s q, StrictName s q ∧ (∀ i, Coherent (a i) (m i) (p i) q) ∧
      ∀ i d, s (a i d) = m i (r i d) := by
  obtain ⟨q,hq,rq,old⟩ := readable_limit (fun i => (a i).toBoundedLatticeHom) inj
    (fun i x => p i (stonePull (m i).toBoundedLatticeHom x)) (fun i _ => (hp i).charge _)
    (fun i d => readable_pull _ _ (Relative.proj_gc (m i)) ((hp i).read d)) agree
  obtain ⟨s,hs⟩ := support_name q hq rq
  exact ⟨s,q,hs,old,fun i => Coherent.support _ _ (hp i) hs (old i)⟩

omit [Preorder ι] [Nonempty ι] [IsDirectedOrder ι] in
theorem limit_active (hp : ∀ i, StrictName (r i) (p i)) (hs : StrictName s q)
    (old : ∀ i, Coherent (a i) (m i) (p i) q)
    (inj : ∀ i, Function.Injective (m i)) {d : B}
    (i) (b) (le : a i b ≤ d) (hit : r i b ≠ ⊥) : s d ≠ ⊥ := by
  intro e
  have off := bot_unique ((hs.mono le).trans_eq e)
  rw [Coherent.support _ _ (hp i) hs (old i)] at off
  exact hit (inj i (off.trans (BotHomClass.map_bot _).symm))

variable {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    [CountablyGenerated Ω] [CountablyGenerated Λ] {μ : Measure Ω} {ν : Measure Λ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem new_limit (I : ∀ i, NameIntegral (p i)) (K : NameIntegral q)
    (coh : ∀ i, Coherent (a i) (m i) (p i) q)
    (w : ∀ i, CompleteLatticeHom (S i) W)
    (nested : ∀ i j, i ≤ j → range (w i) ⊆ range (w j))
    (dense : ∀ x, x ≠ ⊥ → ∃ i d, w i d ≠ ⊥ ∧ w i d ≤ x)
    (u : ∀ i, CompleteLatticeHom (S i) (Extension μ (A i)))
    (v : ∀ i, CompleteLatticeHom (S i) (Extension ν (M i)))
    (U : CompleteLatticeHom W (Extension μ B))
    (V : CompleteLatticeHom W (Extension ν N))
    (ul : ∀ i z, U (w i z) = rebase μ (a i) (u i z))
    (vl : ∀ i z, V (w i z) = rebase ν (m i) (v i z))
    {H : Set Ω} (mH : MeasurableSet H) {T : Set Λ} (mT : MeasurableSet T)
    (old : ∀ i z, (I i).massOp.run (massAt μ H (u i z)) = massAt ν T (v i z))
    (x : W) : K.massOp.run (massAt μ H (U x)) = massAt ν T (V x) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let D := {d | ∃ i, d ∈ range (w i)}
  have zero : ⊥ ∈ D := ⟨i₀,⊥,by simp⟩
  have one : ⊤ ∈ D := ⟨i₀,⊤,by simp⟩
  have inter : ∀ x ∈ D, ∀ y ∈ D, x ⊓ y ∈ D := by
    rintro x ⟨i,hx⟩ y ⟨j,hy⟩
    obtain ⟨k,l,r⟩ := exists_ge_ge i j
    obtain ⟨b,rfl⟩ := nested _ _ l hx
    obtain ⟨c,rfl⟩ := nested _ _ r hy
    exact ⟨k,b ⊓ c,InfHomClass.map_inf _ _ _⟩
  have den : ∀ y, y ≠ ⊥ → ∃ d ∈ D, d ≠ ⊥ ∧ d ≤ y := by
    intro y hy
    obtain ⟨i,z,n,l⟩ := dense _ hy
    exact ⟨_,⟨i,z,rfl⟩,n,l⟩
  apply dense_identity K U.toBoundedLatticeHom V H mT D zero one inter den _ x
  rintro _ ⟨i,z,rfl⟩
  change K.massOp.run (massAt μ H (U (w i z))) = _
  rw [ul,vl]
  unfold massAt
  rw [integrate_rebase _ _ _ mH,integrate_rebase _ _ _ mT]
  exact (Coherent.integral (I i) K _ _ (coh i)
    (integrate_cont _ _ _ _) ENNReal.one_ne_top (mass_bound H (u i z))).trans
    (congrArg (along (m i).toBoundedLatticeHom).run (old i z))

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
