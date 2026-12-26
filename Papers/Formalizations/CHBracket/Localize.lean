import Formalizations.CHBracket.DiagonalGround
import Formalizations.CHBracket.TestStep

/-!
# Localizing discrete tables of a continuous ground family

The bound is fixed in advance. In particular an entire arbitrarily
large finite table can be read as one letter at a stage.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

open Plan

theorem flat_pi {I T : Type} [Finite I] [TopologicalSpace T] {Y : I → Type}
    {f : T → (∀ i, Y i)} (h : ∀ i, Flat fun x => f x i) : Flat f := by
  intro x
  exact (eventually_all.mpr (fun i => h i x)).mono fun y e => funext e

theorem flat_of_discrete {T Y : Type} [TopologicalSpace T] [TopologicalSpace Y]
    [DiscreteTopology Y] {f : T → Y} (h : Continuous f) : Flat f :=
  fun x => (h.tendsto x).eventually (show ∀ᶠ y in 𝓝 (f x), y = f x from (isOpen_discrete _).mem_nhds rfl)

variable {D : Λ → Type} [∀ i, Inhabited (D i)] [OrderBot Λ] [WellFoundedLT Λ]

theorem localize {Y : ℕ → Type} (p : Full D) (f : ∀ k, A Λ → Y k) (h : ∀ k, Flat (f k)) :
    ∃ q, ∃ l : q ≤ p, ∀ k, ∃ B : Finset (Y k), B.card ≤ width k ∧
      ∀ x, f k (pull l x) ∈ B := by
  let R (k : ℕ) (q : Full D) := ∃ v, ∀ x, f k (q.f x) = v
  have down (k q r) (l : r ≤ q) (u : R k q) : R k r := by
    obtain ⟨v,e⟩ := u
    exact ⟨v,fun x => by simpa only [apply_pull] using e (pull l x)⟩
  have dense (k t) : ∃ r ≤ t, R k r := by
    obtain ⟨r,l,e⟩ := cell_inside (p := t) (N := {z | f k z = f k (t.f default)})
      (h k (t.f default))
    exact ⟨r,l,_,e⟩
  let goal (g : Guard Λ) (t : Full D) := ∀ a : Assignment g.1 g.2, R g.2 (Plan.face g.1 a t)
  obtain ⟨t,_,S,_,u⟩ := omega_fusion (⊤ : Full D) ∅ goal
    (fun _ _ _ e m a => down _ _ _ (e.keep _) (m a))
    (fun g q => (fronts D).decide g q (R g.2) (down _) (fun r _ => dense _ r))
  let l := p.refine_le t.small (fun _ _ => WithTop.coe_lt_top _) t.chart t.fixed
  refine ⟨_,l,fun k => ?_⟩
  have ct : (S k).card ≤ (k+1)*(k+1) := by simpa using (u k).2.1
  choose a ha using (show ∀ σ : Assignment (S k) k, ∃ v, ∀ x,
    f k ((Plan.face (S k) σ t).f x) = v from (u k).2.2)
  refine ⟨Finset.univ.image a,Finset.card_image_le.trans ?_,fun x => ?_⟩
  · rw [Finset.card_univ]; exact face_bound _ _ ct
  have eq : pull l x = t.f x := p.chart.inj (apply_pull l x)
  rw [eq,← cell_center t (S k) k x]
  exact Finset.mem_image.mpr ⟨_,Finset.mem_univ (pattern _ _ _),(ha _ _).symm⟩

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
