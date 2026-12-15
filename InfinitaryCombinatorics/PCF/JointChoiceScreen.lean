import InfinitaryCombinatorics.PCF.WidthScreenSums

/-!
# Adaptive choices from finitely many programs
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
  {N₀ : Point δ → ℕ} {F₀ : Finset Cardinal.{u}} {e : ℕ → ℕ}
  {X₀ : Type u} {A₀ : Set (Point δ × ℕ)} {t₀ : X₀ → Cardinal.{u}}
  {G₀ : X₀ → Finset Cardinal.{u}} {L₀ : Ideal X₀}
  {d₁ : X₀ → ℕ} {H₀ : Finset Cardinal.{u} → ℕ}
  {Λ : Type u} {H₁ : Λ → Finset Cardinal.{u} → ℕ} {w : Λ → X₀ → Cardinal.{u}}
  {p : Λ → Finset Cardinal.{u} → Finset Cardinal.{u}}
/-- After the family and its outer law are fixed, use an arbitrary
finite list of programs and choose between those at each support
index. This does not assume that the law is countably complete. -/
theorem JointScreenFamily.switch
    (h : JointScreenFamily k μ B Y₀ i U V τ F₀ p H₁ G₀ w L₀)
    (hs : SiteScheduleWitness k μ B Y₀ i τ U V)
    (hu : ℵ₀ < δ) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (e : X₀ → Λ) (R : Finset Λ) (he : L₀.Eventually fun x => e x ∈ R)
    (J : X₀ → Point δ → ℕ → Point δ → Ideal (Point δ))
    (hh : ∀ x j m, UniversalAnchorKernel μ B Y₀ i (J x j m))
    (M : X₀ → Point δ → ℕ) :
    HasTrueCofinality (frame (fun x => w (e x) x) L₀) (length τ) ∧
    HasTrueCofinality (frame (rowArray k) (scheduledScreenSum B U V
      (fun x => p (e x) (G₀ x)) (fun x => H₁ (e x) (p (e x) (G₀ x))) L₀ J M)) (length τ) := by
  obtain ⟨r,_,hr⟩ := h.ultra.exists_eventually_of_finset_cover
    (P := fun r x => r = e x) R (L₀.eventually_mono he fun x hx => ⟨e x,hx,rfl⟩)
  have hU := (hs.emission.join hs.source.ultra 0).ultra
  have hw (z x) : (w z x).IsRegular := by
    let W := screenSignal B (U.fubini V) (p z (G₀ x)) (H₁ z (p z (G₀ x)))
    have hW : W.IsUltrafilterDual := screenSignal_ultra hU
    obtain ⟨ρ,hρ,ht⟩ := ultra_tcf_indexed (rowArray_regular hk) hW
    exact unique_tcf _ ht (((h.run z).value x).initial_signal hk hp hs.emission hs.source.ultra) ▸ hρ
  have ht : τ.IsRegular := by
    obtain ⟨ρ,hρ,ht⟩ := ultra_tcf_indexed (hw r) h.ultra
    exact unique_tcf _ ht (h.run r).outer ▸ hρ
  have ho := tcf_of_eventual_eq (hw r) (fun x => hw (e x) x) h.ultra.1 ht
    (L₀.eventually_mono hr fun x hx => congrArg (fun z => w z x) hx) (h.run r).outer
  have hpX (z) : #X₀ < rowArray k z := by
    have hl : #(Point δ) ≤ #(Point δ × ℕ) :=
      mk_le_of_injective (f := fun t => (t,0)) fun _ _ h => congrArg Prod.fst h
    exact (((h.run r).size_lt hu).trans_eq (mk_ord_toType δ).symm).trans_le hl
      |>.trans (rowArray_progressive hk hp z)
  refine ⟨ho,?_⟩
  exact ScheduledGraphValue.stable_sum (G₀ := fun x => p (e x) (G₀ x))
    (d₁ := fun x => H₁ (e x) (p (e x) (G₀ x))) (fun x => (h.run (e x)).value x)
    hk hp hs.emission hs.source.ultra hpX h.ultra ho J hh M

end InfinitaryCombinatorics.PCF
