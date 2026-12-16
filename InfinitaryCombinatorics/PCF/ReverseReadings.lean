import InfinitaryCombinatorics.PCF.ReversalPacket

/-!
# Mixed panels: the two flanks agree while the unchanged middle jumps
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {W : Point δ → Ideal (Point δ)} {s : ℕ → Point δ → Point δ} {l : ℕ}
  {A : Type u} {J' : Ideal A} {p : A → Point δ × ℕ}
  {r m g : ℕ → ℕ} {z : Point δ → Point δ} {B : Point δ → ℕ}
  {τ₀ : Cardinal.{u}} {r₀ : ℕ}
  {f : ℕ → Cardinal.{u}} {o : A → Point δ} {y : A → ℕ}
noncomputable section
def movingRow (k : Point δ → Cardinal.{u}) (l : A → Point δ) (n : A → ℕ)
    (x : A) := finStep (k (l x)) (n x + 1)

end

structure ReverseReadings (k : Point δ → Cardinal.{u}) (i : Point δ) (J' : Ideal A)
    (l o v : A → Point δ) (n r : A → ℕ) : Prop where
  order : J'.Eventually fun x => l x < o x ∧ o x < v x ∧ v x < i ∧
    omegaStep (k (o x)) ≤ k (v x)
  left : ∀ τ, HasTrueCofinality (frame (movingRow k l n) J') (length τ) ↔
    FloorReading (k i) J' r τ
  right : ∀ τ, HasTrueCofinality (frame (movingRow k v n) J') (length τ) ↔
    FloorReading (k i) J' r τ
  middle : HeightDiverges J' n → ∀ τ, HasTrueCofinality (frame (movingRow k o n) J')
    (length τ) → omegaStep (omegaStep (k i)) < τ

theorem ReversalPacket.left_base (v : ReversalPacket k G E T W s i U m r f B z)
    (h : CutRowData k μ G C) : ∀ ρ < k i, U.Eventually fun j => ρ < k (z j) := by
  intro ρ hρ
  have hi := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) v.cut.strict_limit)
  obtain ⟨j,hj,hk⟩ := h.continuous i hi ρ hρ
  exact U.eventually_mono (v.earlier _ hj) fun _ hx => hk.trans (h.strict hx)

end InfinitaryCombinatorics.PCF
