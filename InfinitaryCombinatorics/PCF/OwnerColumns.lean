import InfinitaryCombinatorics.PCF.OwnerSeparated

/-!
# Native η values and all leaves on the two sides of the spectral separation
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

theorem SharedCutWitness.owner_law (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (v : ProfileRectangle k i Y Z e x q h r g) (hj : j ∈ range e) :
    (innerCutLaw x j).Eventually (ownerPacket Z q j) := by
  let D := innerCutLaw x j
  exact D.eventually_mono (D.eventually_and (v.retain j hj) (w.source.cells j hj))
    fun _ hh => ⟨hh.1,hh.2.1⟩

theorem SharedCutWitness.original_packet (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (v : ProfileRectangle k i Y Z e x q h r g) (hk : ∀ j, ℵ₀ ≤ k j) (hj : j ∈ range e)
    (n : ℕ) :
    ownerSpectrum Z q (horizontalRow k n) j =
      insert (L n j) (horizontalRow k n '' ownerPacket Z q j) :=
  ownerSpectrum.full (fun l => rowArray_regular hk (l,n)) (w.packet_range v.sub j)
    (w.owner_law v hj) (fun _ hu he => (w.source.inner j hj).stable _ hu he n)

/-- A cell label is an endpoint of the chosen outer EUB at that
owner, and an actual cofinality of the whole inner profile. -/
structure NativeEndpoint (d : ProfileRequest k e x L c a R)
    (g : Point δ → Ordinal.{u}) (j : Point δ) (τ : Cardinal.{u}) : Prop where
  regular : τ.IsRegular
  earlier : τ < L (d.row+1) j
  persist : ∀ U : Ideal (Point δ), U.IsProper → (innerCutLaw x j).Le U →
    HasTrueCofinality (frame (endpointCofs g) U) (length τ)

def EndpointSource (d : ProfileRequest k e x L c a R) (i : Point δ)
    (q : Point δ → Point δ) (g : Point δ → Ordinal.{u}) (p : Point δ → Cardinal.{u}) : Prop :=
  let J := (Ideal.finiteSet ℕ).pushforward e
  ∃ α ∈ d.cuts, ∃ u : Section (L (d.row+1)),
    SplitCutReadings J (innerCutLaw x) d.inner d.outer d.flat α u g (k i)
      (finStep (k i) (d.rank+1)) ∧
    SplitBoundary J (innerCutLaw x) d.inner u g ∧
    ScaleCut (J.fubini (innerCutLaw x)) (flattenScale q d.inner d.outer) α g ∧
    p = endpointCofs (sectionOrd u) ∧
    J.Eventually fun j => NativeEndpoint d g j (p j)

end InfinitaryCombinatorics.PCF
