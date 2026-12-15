import InfinitaryCombinatorics.PCF.RelayStationarity

/-!
# Repeated prefix testing with the original receiver hypotheses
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
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {Q S A₁ D₁ E₁ : Set (Point δ)}
  {A₀ : Set (Point δ × ℕ)}
/-- Pin the additional labels *before* constructing the second
terrace. An arbitrary second generator system need not test them. -/
theorem ReceiverData.second_pass (h : ReceiverData k μ C D B P r f)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hr : R ⊆ D) (hR : IsClub R) (hdm : DominantTrace k μ B E R) :
    ∃ D₁ G P₁ r₁ f₁, ReceiverData k μ R D₁ G P₁ r₁ f₁ ∧ TestsDefects k μ G R := by
  obtain ⟨G,hG,ht⟩ := hdm.marked_system (fun j => (hu.trans (hk j)).le)
    (fun j => (mk_ord_toType δ).trans_lt (hk j))
  have hs (i) (hi : i ∈ R) := hc.singular hg (h.limits _ (hr hi)) hu (hk i)
  have hrow (n) (ρ) (hρ : ρ < μ)
      (hon : OnSupport (fun j => finStep (k j) (n+1)) R ρ) :=
    h.rows n ρ hρ (hon.mono (hr.trans h.sub))
  obtain ⟨P',r',hl⟩ := traceTerrace_of_club hd hu hk hG hw hR hs hrow
  obtain ⟨D',hd',hD',hl',f',hle,ht'⟩ := hl.receiver_tests hm hd hu hk hb hg hc hw hG hR
  exact ⟨D',G,P',r',f',⟨hR,hrow,hD',hd',hl',hG,hl,hle,ht'⟩,ht⟩

end InfinitaryCombinatorics.PCF
