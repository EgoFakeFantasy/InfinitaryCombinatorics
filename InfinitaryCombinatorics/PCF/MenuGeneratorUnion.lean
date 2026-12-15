import InfinitaryCombinatorics.PCF.OrbitGraphLabels

/-!
# Every auxiliary generator system recovers the terminal label from the graph menu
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
/-- Change the generator system *after* fixing the graph menu. The resulting
union still carries the terminal value. This is an assertion on the union
of generators, not yet a computation of the spectrum of the labels. -/
theorem SiteScheduleWitness.menu_union (h : SiteScheduleWitness k μ B Y₀ i τ U V)
    (hY : TracePlateau k μ B (Y₀ 0) d₀)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hd : d₀ ≤ d)
    {B' : Cardinal.{u} → Set (Point δ × ℕ)} (hB' : JechSystem (rowArray k) B') :
    OnSupport (rowArray k)
      (B τ ∩ ⋃ ν ∈ orbitGraphLabels k μ B Y₀ i U V τ d, B' ν) τ := by
  classical
  let X := orbitGraphLabels k μ B Y₀ i U V τ d
  let S := B τ ∩ ⋃ ν ∈ X, B' ν
  letI : Nonempty (Point δ × ℕ) := ⟨(i,0)⟩
  obtain ⟨F,hF,hcov⟩ := hB.compact_cover (rowArray_regular hk)
    (rowArray_progressive hk hp) S
  by_contra hn
  have hlo (γ) (hγ : γ ∈ F) : γ < τ := by
    obtain ⟨W,hW,hn',ht⟩ := hF γ hγ
    have hS : W.Eventually S := (hW.small_or_compl_small S).resolve_left hn'
    have hle := hB.tcf_le_of_mem hW ht (W.eventually_mono hS fun _ hx => hx.1)
    exact lt_of_le_of_ne hle fun he => hn ((congrArg (OnSupport (rowArray k) S) he).mp (hF γ hγ))
  have hm := h.menu hY hk hp hw hB hlo hd
  obtain ⟨ν,hl,_,hv⟩ := hm.avoid
  have hx : ν ∈ X := ⟨hl,F,hlo,hv⟩
  have hu := (h.emission.join h.source.ultra 0).ultra
  have ha := pairedRow_generator hk hp hB' hu hv.initial
  have he := (U.fubini V).eventually_and hm.clear
    ((U.fubini V).eventually_and (h.screen_top hY hk hp hB hd F) ha)
  apply hu.1.not_eventually_false
  apply (U.fubini V).eventually_mono he
  intro t ht
  have hs : (t,screenHeight B F d t + 1) ∈ S :=
    ⟨ht.2.1,mem_iUnion₂.mpr ⟨ν,hx,ht.2.2⟩⟩
  obtain ⟨γ,hγ,hg⟩ := hcov _ hs
  exact ht.1.2 _ hγ hg

end InfinitaryCombinatorics.PCF
