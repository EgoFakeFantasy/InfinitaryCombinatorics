import InfinitaryCombinatorics.PCF.PersistentFloorSaturation

/-!
# Joint reflection of terminal and finite generator tests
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
/-- Each possible generator hit at the receiving law must already occur
at the emitting site. Here row zero is the terminal row. -/
structure ReflectingSiteLaw (μ : Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (C : Set (Point δ)) (i j : Point δ) (W : Ideal (Point δ)) : Prop where
  cut : CutLaw C i W
  reflect : ∀ n : ℕ, ∀ γ < μ, (W.Eventually fun t => (t,n) ∈ B γ) → (j,n) ∈ B γ

theorem ReflectingSiteLaw.enlarge (h : ReflectingSiteLaw μ B C i j W) (hc : C ⊆ D) :
    ReflectingSiteLaw μ B D i j W :=
  ⟨h.cut.enlarge hc,h.reflect⟩

theorem ReflectingSiteLaw.cluster {𝒜 : Set (Ideal (Point δ))} (h : LawCluster 𝒜 W)
    (ha : ∀ Z ∈ 𝒜, ReflectingSiteLaw μ B C i j Z) :
    ReflectingSiteLaw μ B C i j W := by
  refine ⟨h.cut fun Z hz => (ha Z hz).cut,?_⟩
  intro n γ hγ he
  by_contra hn
  have hs : W.Small (fun t => (t,n) ∈ B γ) := h.small _ fun Z hz =>
    ((ha Z hz).cut.ultra.small_iff_not_eventually _).mpr
      (fun ht => hn ((ha Z hz).reflect n γ hγ ht))
  exact (h.ultra.small_iff_not_eventually _).mp hs he

theorem TerminalPanel.reflecting_sites (h : TerminalPanel k μ B C i U V b)
    (hk : ∀ j, ℵ₀ ≤ k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) :
    U.Eventually fun j => ReflectingSiteLaw μ B C i j (V j) := by
  apply U.eventually_mono h.anchored
  rintro j ⟨_,_,_,hp,hc,ha⟩
  refine ⟨h.law j,?_⟩
  rintro (_|n) γ hγ he
  · exact ha.terminal hk hw hB hp hc hγ he
  · exact ha n γ hγ he

end InfinitaryCombinatorics.PCF
