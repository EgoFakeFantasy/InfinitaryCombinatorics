import InfinitaryCombinatorics.PCF.TerminalOmission

/-!
# Omissions which cannot be discarded by club thinning

The marker, system and containing trace are fixed before the
test club. The witnessing tail law, its cut and the missing
label may depend on that club.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d e : ℕ} {D : Set (Point δ)}
  {P : ℕ → Set (Point δ)} {r : ℕ → ℕ}

  {f : ℕ → ℕ} {l : Point δ} {A R : Set (Point δ)}

def PersistentOmission (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (D : Set (Point δ))
    (l : Point δ) : Prop :=
  ∀ A : Set (Point δ), IsClub A →
    ∃ i > l, ∃ U τ, CutLaw (D ∩ A) i U ∧ TerminalDefect k μ U τ ∧ (l,0) ∉ B τ

theorem PersistentOmission.laws (h : PersistentOmission k μ B D l)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hA : IsClub A) :
    ∃ i > l, ∃ U τ, CutLaw (OmissionSites k B D l ∩ A) i U ∧
      TerminalDefect k μ U τ ∧ (l,0) ∉ B τ := by
  obtain ⟨i,hl,U,τ,hu,ht,hn⟩ := h A hA
  have he := (hu.enlarge inter_subset_left).omission hk hp hB ht.value hl hn
  refine ⟨i,hl,U,τ,⟨hu.ultra,?_,hu.finalSeg⟩,ht,hn⟩
  exact U.eventually_mono (U.eventually_and he hu.sites) fun _ hj =>
    ⟨⟨hj.1,hj.2.1.2⟩,hj.2.2⟩

theorem PersistentOmission.stationary (h : PersistentOmission k μ B D l)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) :
    PcfProject.Stationary (OmissionSites k B D l) := by
  intro A hA
  obtain ⟨_,_,U,_,hu,_⟩ := h.laws hk hp hB hA
  by_contra hn
  exact hu.ultra.1.not_eventually_of_forall_not (fun j hj => hn ⟨j,hj.1⟩) hu.sites


end InfinitaryCombinatorics.PCF
