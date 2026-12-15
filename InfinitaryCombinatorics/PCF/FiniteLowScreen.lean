import InfinitaryCombinatorics.PCF.PersistentFloorSchedules

/-!
# A finite screen of low labels at a fixed height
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
theorem finite_site_tests {α : Type*} {F : Finset α} {P₁ : α → Point δ → Prop}
    (h : ∀ x ∈ F, U.Eventually (P₁ x)) :
    U.Eventually fun j => ∀ x ∈ F, P₁ x j := by
  classical
  induction F using Finset.induction_on with
  | empty => exact U.eventually_of_forall (by simp)
  | @insert b G _ ih =>
    have he := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    apply U.eventually_mono (U.eventually_and (h b (Finset.mem_insert_self _ _)) he)
    intro j hj x hx
    rcases Finset.mem_insert.mp hx with rfl|ha
    · exact hj.1
    exact hj.2 x ha

/-- The screen excludes the entire finite list simultaneously. -/
def clearsScreen (B : Cardinal.{u} → Set (Point δ × ℕ)) (F₀ : Finset Cardinal.{u})
    (d n : ℕ) (j : Point δ) : Prop :=
  d ≤ n ∧ ∀ γ ∈ F₀, (j,n+1) ∉ B γ

theorem clearsScreen_eventually_iff (hu : U.IsUltrafilterDual) :
    U.Eventually (clearsScreen B F₀ d n) ↔
      d ≤ n ∧ ∀ γ ∈ F₀, ¬ U.Eventually fun j => (j,n+1) ∈ B γ := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · by_contra ht
      exact hu.1.not_eventually_of_forall_not (fun _ hj => ht hj.1) h
    intro γ hγ he
    exact hu.1.not_eventually_of_forall_not
      (fun _ hj => hj.1.2 _ hγ hj.2) (U.eventually_and h he)
  · rintro ⟨ha,hb⟩
    have ht := finite_site_tests (U := U) (F := F₀)
      (P₁ := fun γ j => (j,n+1) ∉ B γ)
      (fun γ hγ => (hu.eventually_or_eventually_not _).resolve_left (hb γ hγ))
    exact U.eventually_mono ht fun _ hj => ⟨ha,hj⟩

end InfinitaryCombinatorics.PCF
