import InfinitaryCombinatorics.PCF.StationaryPanelKernel

/-!
# All-depth anchor laws at one emitting site
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν γ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j : Point δ} {C E T R D : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {n d N : ℕ}
  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {F : Set Cardinal.{u}} {Z Y : Set ℕ} {L : Ideal (ULift.{u} ℕ)}
  {K : Ideal (Point δ × ℕ)}
  {A X : Set (Point δ)} {W : Ideal (Point δ)} {a : ULift.{u} ℕ → Cardinal.{u}}
  {x : ℕ → Point δ} {z : ℕ → Set ℕ} {q : ℕ → Cardinal.{u}}
  {Y₀ : ℕ → Set (Point δ)} {a₀ : ℕ → Cardinal.{u}} {d₀ : ℕ}
  {H : ℕ → Point δ → Ideal (Point δ)} {c : ℕ → Point δ → Cardinal.{u}}
  {s₀ : ℕ → Point δ} {κ : Cardinal.{u}} {R₀ : Set (Point δ)}
  {J : Point δ → ℕ → Point δ → Ideal (Point δ)}
  {M : Point δ → ℕ} {Z₀ : Point δ → Ideal (Point δ)}
/-- We restrict the *query* to labels below μ, not the product. The
index n=0 denotes the terminal row. -/
def SiteQuery (μ : Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (p : ℕ × {γ : Cardinal.{u} // γ < μ}) (t : Point δ) : Prop :=
  (t,p.1) ∈ B p.2.val

def AnchorLawSpace (μ : Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (Y₀ : ℕ → Set (Point δ)) (i j : Point δ) : Set (Ideal (Point δ)) :=
  {W | ∀ l, ReflectingSiteLaw μ B (Y₀ l) i j W}

theorem anchor_law_space_closed (h : LawCluster (AnchorLawSpace μ B Y₀ i j) W) :
    W ∈ AnchorLawSpace μ B Y₀ i j :=
  fun l => ReflectingSiteLaw.cluster h fun _ hw => hw l

theorem TerminalPanel.anchor_law_spaces (h : TerminalPanel k μ B (⋂ l, Y₀ l) i U V b)
    (hk : ∀ j, ℵ₀ ≤ k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) :
    U.Eventually fun j => (AnchorLawSpace μ B Y₀ i j).Nonempty :=
  U.eventually_mono (h.reflecting_sites hk hw hB) fun j hj =>
    ⟨V j,fun l => hj.enlarge (iInter_subset _ l)⟩

end InfinitaryCombinatorics.PCF
