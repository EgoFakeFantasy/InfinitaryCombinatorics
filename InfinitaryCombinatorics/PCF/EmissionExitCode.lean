import InfinitaryCombinatorics.PCF.FirstScreenExit

/-!
# One finite exit code for all walks based at an emitting site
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
def ExitAt (B : Cardinal.{u} → Set (Point δ × ℕ)) (F₀ : Finset Cardinal.{u})
    (d n : ℕ) (W : Ideal (Point δ)) : Prop :=
  W.Eventually fun t => screenHeight B F₀ d t = n ∧ clearsScreen B F₀ d n t

theorem SaturatedSiteLaw.decode (h : SaturatedSiteLaw μ B Y₀ i j W)
    (hf : ∀ γ ∈ F₀, γ < μ) (ha : ∃ n, clearsScreen B F₀ d n j) :
    ∃ m ≤ screenHeight B F₀ d j, ExitAt B F₀ d m W ∧
      ∀ H : ℕ → Point δ → Ideal (Point δ), (∀ p, UniversalAnchorKernel μ B Y₀ i (H p)) →
        ∀ p, ExitAt B F₀ d m (anchorWalk H W p) := by
  classical
  have hw := (h.legal 0).cut.ultra
  have hx : clearsScreen B F₀ d (screenHeight B F₀ d j) j := by
    rw [screenHeight,dif_pos ha]
    exact Nat.find_spec ha
  have he : ∃ n, W.Eventually (clearsScreen B F₀ d n) :=
    ⟨_,(h.legal 0).clear hf hx⟩
  let m := Nat.find he
  have hm : W.Eventually (clearsScreen B F₀ d m) := Nat.find_spec he
  have hn (n) (hl : n < m) : ¬ W.Eventually (clearsScreen B F₀ d n) := Nat.find_min he hl
  refine ⟨m,Nat.find_min' he ((h.legal 0).clear hf hx),
    W.eventually_and (law_first_screen_height hw hm hn) hm,?_⟩
  intro H hh p
  have hu := ((h.walk hh p).1.legal 0).cut.ultra
  have hs (n) : (anchorWalk H W p).Eventually (clearsScreen B F₀ d n) ↔
      W.Eventually (clearsScreen B F₀ d n) := by
    rw [clearsScreen_eventually_iff hu,clearsScreen_eventually_iff hw]
    exact and_congr_right fun _ => forall_congr' fun γ => forall_congr' fun hγ =>
      not_congr (h.walk_hits hh p (n+1) (hf γ hγ))
  have hd := (hs m).mpr hm
  exact (anchorWalk H W p).eventually_and
    (law_first_screen_height hu hd fun _ hl h' => hn _ hl ((hs _).mp h')) hd

end InfinitaryCombinatorics.PCF
