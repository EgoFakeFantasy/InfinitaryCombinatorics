import InfinitaryCombinatorics.PCF.CrossSectionRead

/-!
# The same outer test reads each fixed cross-section below the diagonal
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
  {L' : Set (Point δ × ℕ)} {b' : Point δ × ℕ → Cardinal.{u}} {N : ℕ}
def StrictSections (k : Point δ → Cardinal.{u}) (W : Point δ × ℕ → Ideal (Point δ))
    (τ : Cardinal.{u}) (a : ℕ) : Prop :=
  ∀ n ≥ a, ∃ g : Point δ × ℕ → Point δ,
    (∀ x, finStep (k (g x)) (n+1) < τ ∧ HasTrueCofinality
      (frame (pairedRow k (fun _ => n)) (W x)) (length (finStep (k (g x)) (n+1)))) ∧
    ∀ H : Ideal (Point δ × ℕ), H.IsUltrafilterDual → ∃ s, finStep (k s) (n+1) < τ ∧
      HasTrueCofinality (frame (fun x => finStep (k (g x)) (n+1)) H)
        (length (finStep (k s) (n+1))) ∧
      HasTrueCofinality (frame (pairedRow k (fun _ => n)) (H.fubini W))
        (length (finStep (k s) (n+1)))

theorem GuardedReadout.strict_sections
    (h : GuardedReadout k B (terminalFloor k B T d) i q G W)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (ha : ∀ n ≥ N, ∀ V, CutLaw (terminalFloor k B T d) i V →
      ∃ s, finStep (k s) (n+1) < τ ∧ HasTrueCofinality
        (frame (pairedRow k (fun _ => n)) V) (length (finStep (k s) (n+1)))) :
    StrictSections k W τ N := by
  intro n hn
  choose g hlo hg using fun x => ha n hn (W x) (h.law x)
  refine ⟨g,fun x => ⟨hlo x,hg x⟩,fun H hu => ?_⟩
  obtain ⟨s,hs,hv⟩ := ha n hn _ (h.join hu)
  obtain ⟨ν,_,hν⟩ := ultra_tcf_indexed (a := fun x => finStep (k (g x)) (n+1))
    (fun x => finStep_regular (hk (g x)) n) hu
  have hf := fubini_tcf (a := pairedRow k (fun _ => n))
    (fun j => rowArray_regular hk (j,n+1)) (fun j => rowArray_progressive hk hp (j,n+1))
    W (fun x => (h.law x).ultra) hg hu hν
  exact ⟨s,hs,unique_tcf _ hf hv ▸ hν,hv⟩

end InfinitaryCombinatorics.PCF
