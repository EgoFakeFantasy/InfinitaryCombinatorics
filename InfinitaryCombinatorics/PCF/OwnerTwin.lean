import InfinitaryCombinatorics.PCF.OwnerRaw

/-!
# Separate whole owner spectra for distinct prescribed ranks
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ χ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}
  {Z : Set (Point δ)} {N : ℕ}
  {r : ℕ → ℕ} {h t : Point δ → ℕ} {g : ℕ → Point δ → Ordinal.{u}}
  {p y y' : Point δ → Cardinal.{u}} {D : Point δ → Ideal (Point δ)}
  {d : ℕ → ProfileRequest k e x L c a R}

theorem SharedCutWitness.apart (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (v : ProfileRectangle k i Y Z e x q h r g) (hm : r m ≠ r n) :
    ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j =>
      Disjoint (ownerSpectrum Z q (endpointCofs (g m)) j)
        (ownerSpectrum Z q (endpointCofs (g n)) j) := by
  apply ownerSpectrum.avoid (endpointCofs_regular _)
  intro U hu he p hp h₁ h₂
  have heq := unique_tcf _
    (w.fixed_spectrum v hu.1 he hp h₁) (w.fixed_spectrum v hu.1 he hp h₂)
  exact hm (Nat.succ.inj ((finStep_strictMono _).injective heq))

theorem SharedCutWitness.apart_raw (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (v : ProfileRectangle k i Y Z e x q h r g) (hk : ∀ j, ℵ₀ ≤ k j)
    (hm : R ≤ r m) (n : ℕ) :
    ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j =>
      Disjoint (ownerSpectrum Z q (endpointCofs (g m)) j)
        (ownerSpectrum Z q (horizontalRow k n) j) := by
  apply ownerSpectrum.avoid (endpointCofs_regular _)
  intro U hu he p hp h₁ h₂
  exact w.outside_raw v.sub hk hu he hp h₂ hm (w.fixed_spectrum v hu.1 he hp h₁)

end InfinitaryCombinatorics.PCF
