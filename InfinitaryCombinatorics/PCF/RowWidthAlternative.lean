import InfinitaryCombinatorics.PCF.FloorWidthLaw

/-!
# No cofinal set of uniformly narrow pure spectra at the original cut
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

  {a : ℕ → ℕ} {N : ℕ} {Y : Ideal (Point δ)} {M : ℕ → Ideal (Point δ)}
  {b' : ℕ → Cardinal.{u}} {g' : ℕ → ℕ → Point δ} {A' : ℕ → Set (Point δ)}
  {F : Set (Point δ)} {β : Point δ}
  {x : ℕ → Point δ}
def ThinPureRows (k : Point δ → Cardinal.{u}) (R : Set (Point δ))
    (i : Point δ) (ν : Cardinal.{u}) : Prop :=
  ∃ M : ℕ, ∃ S : Set ℕ, IsCofinal S ∧ ∀ n ∈ S,
    ∃ t : Fin M → Cardinal.{u}, ∀ γ < ν,
      AtTail (pairedRow k (fun _ => n)) R i γ → γ ∈ range t

theorem EscapeLine.not_thin (h : EscapeLine k B R i τ α V g x a)
    (hk : ∀ j, ℵ₀ ≤ k j) (hR : R ⊆ E) (hle : k α ≤ ν) :
    ¬ ThinPureRows k E i ν := by
  rintro ⟨L',S,hS,hf⟩
  obtain ⟨p,hp⟩ := h.width hk (L'+1)
  obtain ⟨n,hn,hn'⟩ := hS p
  obtain ⟨t,ht,hIn⟩ := hp n hn'
  obtain ⟨z,hz⟩ := hf n hn
  have aux (m : Fin (L'+1)) : ∃ j, z j = finStep (k (t m)) (n+1) := by
    exact hz _ ((ht m).2.1.trans_le hle)
      ⟨_,(h.step m.val).law.enlarge (fun _ hx => hR hx.1),(ht m).2.2.1⟩
  choose f hf' using aux
  have hi : Function.Injective f := fun m r he =>
    hIn ((hf' m).symm.trans ((congrArg z he).trans (hf' r)))
  simpa using Fintype.card_le_of_injective _ hi

def CoherentWidth (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (R T : Set (Point δ)) : Prop :=
  ∀ i U τ, CutLaw T i U → TerminalDefect k μ U τ →
    ∃ V b g α, ExactPanel k μ B R i U τ V b ∧ NamedProjection k μ i U τ b g α ∧
      ¬ ThinPureRows k R i (k α) ∧
      ∀ A : Set (Point δ), U.Eventually A → ∀ ν < k α, ∀ d : ℕ,
        ∃ x a, EscapeLine k B R i τ α V g x a ∧ a 0 = d ∧ ν < k (g (x 0)) ∧
          ∀ m, x m ∈ A ∩ (T ∩ Iio i)

end InfinitaryCombinatorics.PCF
