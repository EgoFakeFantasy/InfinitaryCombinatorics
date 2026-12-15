import InfinitaryCombinatorics.PCF.ScreenIndex

/-!
# Bound the raw graph carrier by the size of the cut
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
def screenCarrier (i : Point δ) : Set (Point δ × ℕ) :=
  range fun z : Iio i × ℕ => (z.1.val,z.2+1)

theorem screenCarrier_size (hk : ℵ₀ ≤ κ) (hi : #(Iio i) ≤ κ) : #(screenCarrier i) ≤ κ := by
  apply mk_range_le.trans
  simp only [mk_prod,mk_nat,lift_uzero,lift_aleph0]
  exact (mul_le_mul' hi hk).trans_eq (mul_eq_self hk)

theorem screenCarrier_conull (h : CutLaw C i W) (g : Point δ → ℕ) :
    (heightLaw W (fun t n => (t,n+1)) g).Eventually (screenCarrier i) :=
  W.eventually_mono h.sites fun t ht => ⟨(⟨t,ht.2⟩,g t),rfl⟩

theorem ScreenIndex.omit (hγ : γ < τ) :
    ∃ x : ScreenIndex B τ, ∀ y ∈ x.cone, B γ ⊆ screenUnion B y.labels := by
  classical
  have hs : ∀ ν ∈ ({γ} : Finset Cardinal.{u}), ν < τ := by simpa using hγ
  refine ⟨ScreenIndex.ofLabels hs,?_⟩
  intro y hy t ht
  rw [← y.same]
  exact hy ⟨γ,Finset.mem_singleton_self _,ht⟩

end InfinitaryCombinatorics.PCF
