import InfinitaryCombinatorics.PCF.OwnerGrow

/-!
# Native endpoint spectra vary on the same prescribed proper outer law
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
  {η : ℕ → Point δ → Cardinal.{u}} {u : Point δ → ℕ}

theorem EndpointSource.regular {d₀ : ProfileRequest k e x L c a R}
    {g₀ : Point δ → Ordinal.{u}} (hs : EndpointSource d₀ i q g₀ p) :
    ∀ j, (p j).IsRegular := by
  obtain ⟨_,_,_,_,_,_,rfl,_⟩ := hs
  exact endpointCofs_regular _

theorem OwnerBands.read (w : OwnerBands i d g η Z q h u)
    (hw : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (v : ProfileRectangle k i Y Z e x q h (fun m => (d m).rank) g)
    (hj : J.IsProper) (he : ((Ideal.finiteSet ℕ).pushforward e).Le J)
    (ht : J.Eventually fun j => t j ≤ u j) :
    HasTrueCofinality (frame (fun j => η (t j) j) J) (length τ) ↔
      FloorReading (k i) J (fun j => (d (t j)).rank) τ := by
  have hp (j) := (w.source (t j)).regular j
  have ht' : J.Eventually fun j => t j ≤ h j :=
    J.eventually_mono ht fun j h' => h'.trans (w.budget j)
  apply hw.select_spectra v hj he hp ht'
  have ha := he _ w.tests
  exact J.eventually_mono (J.eventually_and ha ht)
    fun _ h' => (h'.1 _ h'.2 _ h'.2).endpoint_mem

end InfinitaryCombinatorics.PCF
