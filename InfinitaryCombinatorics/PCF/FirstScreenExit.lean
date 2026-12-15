import InfinitaryCombinatorics.PCF.ScreenDecoder

/-!
# An omitted terminal coordinate forces a finite exit within every anchored law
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
theorem missing_screen_tail (hk : ∀ j, ℵ₀ ≤ k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (h : ∀ γ ∈ F₀, (j,0) ∉ B γ) (d : ℕ) :
    ∃ a, ∀ n ≥ a, clearsScreen B F₀ d n j := by
  classical
  induction F₀ using Finset.induction_on with
  | empty => exact ⟨d,fun _ hn => ⟨hn,by simp⟩⟩
  | @insert γ F _ ih =>
    obtain ⟨a,ha⟩ := ih (fun _ hm => h _ (Finset.mem_insert_of_mem hm))
    obtain ⟨b,hb⟩ := missing_pure_tail hk hw hB (h γ (Finset.mem_insert_self _ _))
    refine ⟨max a b,?_⟩
    intro n hn
    have ht := ha n ((le_max_left _ _).trans hn)
    refine ⟨ht.1,?_⟩
    intro ρ hρ
    rcases Finset.mem_insert.mp hρ with rfl|hr
    · exact hb n ((le_max_right _ _).trans hn)
    exact ht.2 _ hr

theorem ReflectingSiteLaw.clear (h : ReflectingSiteLaw μ B C i j W)
    (hf : ∀ γ ∈ F₀, γ < μ) (he : clearsScreen B F₀ d n j) :
    W.Eventually (clearsScreen B F₀ d n) :=
  (clearsScreen_eventually_iff h.cut.ultra).mpr
    ⟨he.1,fun γ hγ hh => he.2 γ hγ (h.reflect _ _ (hf γ hγ) hh)⟩

end InfinitaryCombinatorics.PCF
